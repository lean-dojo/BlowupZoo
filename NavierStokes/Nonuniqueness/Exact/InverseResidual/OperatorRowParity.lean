/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowParity
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorExprs
public import Upstream.SymLean.Numerics.RowExprCongr
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurent

/-!
# The parity of the integer rows of the row program of the operator

## Motivation

The forms of the row program of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) are
sums over the nodes of the sine rule only for rows whose nonzero entries sit at the slots of
one parity (`OperatorKernel.abs_rowForm_sub_le`). The exact rows have this parity, but the
rows of the program are rounded. Do the three integer velocity rows and the two integer
pressure rows of the program have the parities of the exact rows?

## The idea

Rounding keeps a zero, so every leaf of the program has its nonzero entries at the slots of
the parity of its family of angular rows: even for the series in `cos (2lθ)`, `sin (2lθ)` and
the Legendre families, odd for the swirl families in `sin ((2l+1)θ)`. The three velocity rows
are row expressions at these leaves, and the parity of an expression is computed from the
parities of its leaves (`RowExpr.par`): each product of a field series and a profile series is
moved by one slot, each field row by `2K + 1` slots, and every term of the radial and of the
polar row comes out odd, every term of the azimuthal row even. The two pressure rows are
multiples of one series on an even family.

## Main results

* `opLeafParity`, `opLeafKind`, `opLeafParity_eq_angParity` (definitions; all 27 leaves): the
  parity of the slots of each leaf, and the family of `angEntry` it comes from.
* `par_velExpr0_eq`, `par_velExpr1_eq`, `par_velExpr2_eq` (scope: all leaf parities, all `K`):
  the parity of each expression is that of its first term.
* `par_velExpr0`, `par_velExpr1`, `par_velExpr2`, `parity_velExpr0`, `parity_velExpr1`,
  `parity_velExpr2` (scope: all `K`): with `opLeafParity` the parities are `1`, `1`, `0`, and
  every sum adds rows of the same parity.
* `hasLaurentParity_coeff_velExpr0`, `hasLaurentParity_coeff_velExpr1`,
  `hasLaurentParity_coeff_velExpr2` (scope: all `L`, `K`, all integer leaves whose nonzero
  entries below the lengths have the parities `opLeafParity`, all integer scalars): the
  entries of the three expressions, read as real numbers, have the parities `1`, `1`, `0` of
  `EvenResidual.evParity`.
* `hasLaurentParity_cut_mul_sum` (scope: all integer scalars and rows with nonzero entries at
  even slots below `n`): the entries of a pressure row, cut at `n` slots, have the parity `0`.
* `twoCos_entry_parity`: the entries `(1, 0, 1)` of the leaf `23` sit at even slots.

## Relations

`RowExpr.par`, `RowExpr.Parity` (`Upstream/SymLean/Numerics/RowExprParity.lean`);
`RowExpr.cast_coeff_parity_of_lt` (`Upstream/SymLean/Numerics/RowExprCongr.lean`);
`velExpr0`, `velExpr1`, `velExpr2`, `opLeafLen` (`Exact/InverseResidual/OperatorExprs.lean`);
`angParity`, `parity_of_mul_sum_mul_ne_zero` (`Exact/InverseResidual/AngularRowParity.lean`);
PDEAtlas `HasLaurentParity`. The hypothesis on the leaves is proved, leaf by leaf, by
`parity_of_round_sum_mul_ne_zero` (the rounded leaves `3` to `22`),
`parity_of_mul_sum_mul_ne_zero` (the leaves `24`, `25`, `26` and the pressure rows),
`parity_of_mul_add_ne_zero` (the leaves `0`, `1`, `2`) with `signedSlot_lam_parity`, and by
`twoCos_entry_parity` (the leaf `23`). The conclusions are the hypotheses `hpx`, `hpy0`, `hpy1`
of `polar_program_row_le` (`Exact/InverseResidual/OperatorRowProgram.lean`).

## What stays open

The hypothesis on the leaves of the record of the November data is not proved here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset

/-! ### The parities of the leaves -/

/-- The parity of the slots of the leaf `i` of the row expressions: `1` for the leaves on the
swirl families (`2`, `5`, `8`, `11` of the field, `15`, `18`, `21` of the profile, `26` of the
table), `0` for the others. -/
def opLeafParity (i : ℕ) : ℕ :=
  cond (Nat.beq i 2 || Nat.beq i 5 || Nat.beq i 8 || Nat.beq i 11 || Nat.beq i 15 ||
    Nat.beq i 18 || Nat.beq i 21 || Nat.beq i 26) 1 0

/-- The family of `angEntry` of the stored rows of the leaf `i`. The leaves `0`, `1`, `2` have
a second family (`2`, `5`, `9`) of the same parity; the profile leaves `13` to `22` have the
families `0, 13, 6, 0, 13, 6, 1, 14, 7, 8` of the profile kinds; the leaf `23`, the row of
`2 cos θ`, has no family and is listed with the even family `10`. -/
def opLeafKind (i : ℕ) : ℕ :=
  List.getD [0, 3, 6, 0, 3, 6, 0, 3, 6, 1, 4, 7, 8, 0, 13, 6, 0, 13, 6, 1, 14, 7, 8, 10, 10,
    11, 6] i 0

/-- **The parity of a leaf is the parity of its family**, for the 27 leaves. -/
theorem opLeafParity_eq_angParity : ∀ i < 27, opLeafParity i = angParity (opLeafKind i) := by
  decide

/-- The second families of the leaves `0`, `1`, `2` have the parities of the first ones. -/
theorem angParity_second_families :
    angParity 2 = angParity 0 ∧ angParity 5 = angParity 3 ∧ angParity 9 = angParity 6 := by
  decide

/-- The entries `(1, 0, 1)` of the leaf `23`, the row of `2 cos θ`, sit at even slots. -/
theorem twoCos_entry_parity {k : ℕ} (h : (if k = 0 ∨ k = 2 then 1 else 0 : ℤ) ≠ 0) :
    k % 2 = 0 := by
  by_cases hk : k = 0 ∨ k = 2
  · omega
  · exact absurd (ite_eq_right hk) h

/-! ### The parities of the three expressions -/

/-- The parity of the radial expression is that of its first term, the field row `0` moved by
`2K + 1` slots, for any parities of the leaves. -/
theorem par_velExpr0_eq (π : ℕ → ℕ) (K : ℕ) :
    RowExpr.par π (velExpr0 K) = (π 0 + (2 * K + 1)) % 2 := rfl

/-- The parity of the polar expression is that of its first term, the field row `1` moved by
`2K + 1` slots, for any parities of the leaves. -/
theorem par_velExpr1_eq (π : ℕ → ℕ) (K : ℕ) :
    RowExpr.par π (velExpr1 K) = (π 1 + (2 * K + 1)) % 2 := rfl

/-- The parity of the azimuthal expression is that of its first term, the field row `2` moved
by `2K + 1` slots, for any parities of the leaves. -/
theorem par_velExpr2_eq (π : ℕ → ℕ) (K : ℕ) :
    RowExpr.par π (velExpr2 K) = (π 2 + (2 * K + 1)) % 2 := rfl

/-- The radial expression has the parity `1`. -/
theorem par_velExpr0 (K : ℕ) : RowExpr.par opLeafParity (velExpr0 K) = 1 := by
  rw [par_velExpr0_eq]
  change (0 + (2 * K + 1)) % 2 = 1
  omega

/-- The polar expression has the parity `1`. -/
theorem par_velExpr1 (K : ℕ) : RowExpr.par opLeafParity (velExpr1 K) = 1 := by
  rw [par_velExpr1_eq]
  change (0 + (2 * K + 1)) % 2 = 1
  omega

/-- The azimuthal expression has the parity `0`. -/
theorem par_velExpr2 (K : ℕ) : RowExpr.par opLeafParity (velExpr2 K) = 0 := by
  rw [par_velExpr2_eq]
  change (1 + (2 * K + 1)) % 2 = 0
  omega

/-- A move by `2K + 1` slots changes the parity as a move by one slot. -/
theorem add_two_mul_add_one_mod_two (c K : ℕ) : (c + (2 * K + 1)) % 2 = (c + 1) % 2 := by
  omega

/-- Every sum of the radial expression adds rows of the same parity. -/
theorem parity_velExpr0 (K : ℕ) : RowExpr.Parity opLeafParity (velExpr0 K) := by
  simp only [velExpr0, prodE, widenE, RowExpr.Parity, RowExpr.par,
    add_two_mul_add_one_mod_two]
  decide

/-- Every sum of the polar expression adds rows of the same parity. -/
theorem parity_velExpr1 (K : ℕ) : RowExpr.Parity opLeafParity (velExpr1 K) := by
  simp only [velExpr1, prodE, prodCosE, widenE, RowExpr.Parity, RowExpr.par,
    add_two_mul_add_one_mod_two]
  decide

/-- Every sum of the azimuthal expression adds rows of the same parity. -/
theorem parity_velExpr2 (K : ℕ) : RowExpr.Parity opLeafParity (velExpr2 K) := by
  simp only [velExpr2, prodE, prodCosE, widenE, RowExpr.Parity, RowExpr.par,
    add_two_mul_add_one_mod_two]
  decide

/-! ### The three velocity rows -/

section VelocityRows

variable {L K : ℕ} {cl : ℕ → ℕ → ℤ}

/-- **The integer radial velocity row has the parity `1`.** For integer leaves whose nonzero
entries below the lengths `opLeafLen L K i` sit at slots of the parities `opLeafParity i`, and
any integer scalars: a nonzero entry of `velExpr0`, read as a real number, sits at an odd
slot. -/
theorem hasLaurentParity_coeff_velExpr0 (z : ℕ → ℤ)
    (hc : ∀ i, ∀ q < opLeafLen L K i, cl i q ≠ 0 → q % 2 = opLeafParity i) :
    HasLaurentParity 1
      fun q ↦ ((RowExpr.coeff (opLeafLen L K) cl z (velExpr0 K) q : ℤ) : ℝ) := by
  intro q hq
  exact (RowExpr.cast_coeff_parity_of_lt z hc (velExpr0 K) (parity_velExpr0 K) hq).trans
    (par_velExpr0 K)

/-- **The integer polar velocity row has the parity `1`**: the statement of
`hasLaurentParity_coeff_velExpr0` for `velExpr1`. -/
theorem hasLaurentParity_coeff_velExpr1 (z : ℕ → ℤ)
    (hc : ∀ i, ∀ q < opLeafLen L K i, cl i q ≠ 0 → q % 2 = opLeafParity i) :
    HasLaurentParity 1
      fun q ↦ ((RowExpr.coeff (opLeafLen L K) cl z (velExpr1 K) q : ℤ) : ℝ) := by
  intro q hq
  exact (RowExpr.cast_coeff_parity_of_lt z hc (velExpr1 K) (parity_velExpr1 K) hq).trans
    (par_velExpr1 K)

/-- **The integer azimuthal velocity row has the parity `0`**: the statement of
`hasLaurentParity_coeff_velExpr0` for `velExpr2`, with even slots. -/
theorem hasLaurentParity_coeff_velExpr2 (z : ℕ → ℤ)
    (hc : ∀ i, ∀ q < opLeafLen L K i, cl i q ≠ 0 → q % 2 = opLeafParity i) :
    HasLaurentParity 0
      fun q ↦ ((RowExpr.coeff (opLeafLen L K) cl z (velExpr2 K) q : ℤ) : ℝ) := by
  intro q hq
  exact (RowExpr.cast_coeff_parity_of_lt z hc (velExpr2 K) (parity_velExpr2 K) hq).trans
    (par_velExpr2 K)

end VelocityRows

/-! ### The two pressure rows -/

/-- **A pressure row of the program, cut at its `n` slots, has the parity `0`.** If every
nonzero entry `Λ l k`, `l < L`, `k < n`, of the stored rows sits at an even slot, then a
nonzero entry of `k ↦ 2 ^ u ∑_l s_l Λ_l k` below `n`, read as a real number, sits at an even
slot. The cut is needed: past its end a stored row reads the bias. -/
theorem hasLaurentParity_cut_mul_sum {L n u : ℕ} {s : ℕ → ℤ} {Λ : ℕ → ℕ → ℤ}
    (hΛ : ∀ l < L, ∀ k < n, Λ l k ≠ 0 → k % 2 = 0) :
    HasLaurentParity 0
      fun k ↦ ((if k < n then 2 ^ u * ∑ l ∈ range L, s l * Λ l k else 0 : ℤ) : ℝ) := by
  intro k hk
  have hk' : ((if k < n then 2 ^ u * ∑ l ∈ range L, s l * Λ l k else 0 : ℤ) : ℝ) ≠ 0 := hk
  by_cases hlt : k < n
  · rw [ite_eq_left hlt] at hk'
    have h : (2 : ℤ) ^ u * ∑ l ∈ range L, s l * Λ l k ≠ 0 := fun h0 ↦
      hk' (by rw [h0, Int.cast_zero])
    exact parity_of_mul_sum_mul_ne_zero (Λ := fun l ↦ Λ l k) (fun l hl ↦ hΛ l hl k hlt) h
  · rw [ite_eq_right hlt, Int.cast_zero] at hk'
    exact absurd rfl hk'

end NavierStokes.Nonuniqueness.Exact.InverseResidual
