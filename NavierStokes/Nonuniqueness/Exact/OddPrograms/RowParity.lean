/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVelFamily
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsNear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The parities of the slots of the rows of the odd row program

## Motivation

`ResidualRowsNear` asks that the integers of the three rows of the residual of a stored odd
field vanish off the slots of one parity: the even slots for the radial and the polar row, the
odd slots for the azimuthal row. A rule for an integral in `θ` drops half of its terms with
this. Where does the parity of the rows of the program come from?

## The idea

A stored angular row of the odd family has its entries on the slots of one parity. The zonal
harmonics of odd degree, the polar angular basis, `cos ((2l+1)θ)` and the quotient of
`sin ((2l+2)θ)` by `sin θ` have odd frequencies; `sin ((2l+2)θ)`, its derivative and its
angular Laplacian have even ones; and the centre of a row is an even slot. A leaf of the
program is a sum over the columns of integers times entries of stored rows of one parity,
rounded or multiplied by a power of two, so its nonzero entries sit on the slots of that
parity. The three row expressions add rows of one parity each for these parities of the
leaves, and the parity of the result is `residualSlotParity`.

## Main results

* `fieldFamilyParity`, `profileFamilyParity`, `residualLeafParity`: the parities of the slots
  of the thirteen families of stored rows of the fields, of the seven of the profile and of
  the 27 leaves, as tables.
* `fieldFamilyParity_leafFam`, `fieldFamilyParity_leafFam₂`, `profileFamilyParity_leafFam`
  (the 27 leaves): a leaf has the parity of the families that it reads.
* `RowKernel.leafRow_parity` (scope: all records whose stored rows have these parities, all
  integer vectors, fields, leaves and slots below the length of the leaf): a nonzero entry of
  a leaf sits on a slot of the parity of the leaf.
* `par_velExprOf`, `parity_velExprOf` (all `K`, the three components): the three expressions
  add rows of one parity, and their parity is `residualSlotParity`.
* `coeff_velExprOf_parity` (all integer leaves with the parities `residualLeafParity`, all
  integer scalars, all slots): a nonzero entry of the row `k` sits on a slot of the parity
  `residualSlotParity k`.

## Relations

`RowKernel.leafRow`, `leafVec`, `leafFam`, `leafVec₂`, `leafFam₂` (`LeafRows.lean`);
`residualSlotParity` (`RowsNear.lean`); `RowExpr.par`, `RowExpr.Parity`,
`RowExpr.coeff_parity_of_lt` (`Upstream/SymLean/Numerics/RowExprParity.lean`,
`RowExprCongr.lean`); `par_velExpr0_eq`, `par_velExpr1_eq`, `par_velExpr2_eq`,
`parity_of_mul_add_ne_zero`, `parity_of_round_sum_mul_ne_zero`,
`parity_of_mul_sum_mul_ne_zero`, `twoCos_entry_parity` and `velExprOf` of the even program
(`Exact/InverseResidual/OperatorRowParity.lean`, `AngularRowParity.lean`,
`OperatorVelFamily.lean`). The even program has the parities `opLeafParity`: there the fields
are even and the swirl leaves alone sit on odd slots.

## What stays open

That the stored rows of a record have the parities `fieldFamilyParity` and
`profileFamilyParity` is a hypothesis here; it is a property of the stored literals. For the
records of the November data it is `RowKernel.lam_parity_of_base_eq`,
`RowKernel.plam_parity_of_base_eq` (`ExactCert/OddPrograms/AngularNear.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The parities of the families and of the leaves -/

/-- The parity of the slots of the stored angular rows of the family `f` of the odd fields:
`1` for the families of odd frequencies (`0`, `1`, `2` the zonal harmonics of odd degree, `3`,
`4`, `5` the polar basis, `8` the quotient of `sin ((2l+2)θ)` by `sin θ`, `10` and `12` the
rows of the pressure), `0` for the others. -/
def fieldFamilyParity (f : ℕ) : ℕ := List.getD [1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1] f 0

/-- The parity of the slots of the stored angular rows of the family `f` of the profile: `1`
for the two swirl families `4` and `5`, `0` for the others. -/
def profileFamilyParity (f : ℕ) : ℕ := List.getD [0, 0, 0, 0, 1, 1, 0] f 0

/-- The parity of the slots of the leaf `i` of the row program of an odd field: `0` for the
leaves on the swirl families of the field (`2`, `5`, `8`, `11`, `26`), for the leaves of the
profile off its swirl (`13`, `14`, `16`, `17`, `19`, `20`, `22`) and for the row of `2 cos θ`
(`23`); `1` for the others. -/
def residualLeafParity (i : ℕ) : ℕ :=
  List.getD [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0] i 0

/-- A leaf of a field has the parity of the family of its first series. -/
theorem fieldFamilyParity_leafFam :
    ∀ i < 27, i ≤ 12 ∨ 24 ≤ i → fieldFamilyParity (leafFam i) = residualLeafParity i := by
  decide

/-- A leaf with two series has the parity of the family of its second series. -/
theorem fieldFamilyParity_leafFam₂ :
    ∀ i < 27, i ≤ 2 ∨ i = 24 ∨ i = 25 →
      fieldFamilyParity (leafFam₂ i) = residualLeafParity i := by
  decide

/-- A leaf of the profile has the parity of its family. -/
theorem profileFamilyParity_leafFam :
    ∀ i < 27, 13 ≤ i → i ≤ 22 → profileFamilyParity (leafFam i) = residualLeafParity i := by
  decide

/-! ### The leaves -/

namespace RowKernel

variable (K : RowKernel)

/-- **A nonzero entry of a leaf sits on a slot of the parity of the leaf.** For a record with
`r₂ ≥ 1` whose stored rows of the fields and of the profile have nonzero entries only on the
slots of the parities `fieldFamilyParity` and `profileFamilyParity`, all integer vectors `x`,
every field `j`, every leaf `i` and every slot `q` below the length of the leaf: if the entry
`q` of `leafRow x j i` is not zero, then `q` has the parity `residualLeafParity i`. -/
theorem leafRow_parity (hr : 1 ≤ K.base.r₂)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    (hplam : ∀ f < 7, ∀ l < K.base.K, ∀ k < K.base.nP,
      signedSlot K.base.W₂ k (K.base.plam f l) ≠ 0 → k % 2 = profileFamilyParity f)
    (x : ℕ → ℕ → ℤ) (j : ℕ) {i q : ℕ} (hq : q < opLeafLen K.base.L K.base.K i)
    (h : K.leafRow x j i q ≠ 0) : q % 2 = residualLeafParity i := by
  by_cases h27 : 27 ≤ i
  · rw [K.leafRow_of_le x j h27] at h
    exact absurd rfl h
  have hi : i < 27 := by omega
  by_cases hA : i ≤ 2 ∨ i = 24 ∨ i = 25
  · obtain ⟨-, hf₁, -, hf₂⟩ := leafVec_lt_of_moved hA
    have hq' : q < K.base.nA := by
      rw [← K.base.opLeafLen_eq_nA (i := i) (by omega)]
      exact hq
    rw [K.leafRow_of_moved_two x j hA] at h
    exact parity_of_mul_add_ne_zero
      (fun l hl hne ↦ (hlam _ hf₁ l hl q hq' hne).trans
        (fieldFamilyParity_leafFam i hi (by omega)))
      (fun l hl hne ↦ (hlam _ hf₂ l hl q hq' hne).trans (fieldFamilyParity_leafFam₂ i hi hA)) h
  by_cases h12 : i ≤ 12
  · have h3 : 3 ≤ i := by omega
    have hq' : q < K.base.nA := by
      rw [← K.base.opLeafLen_eq_nA (i := i) (Or.inl h12)]
      exact hq
    rw [K.leafRow_of_rounded_field x j h3 h12] at h
    exact parity_of_round_sum_mul_ne_zero hr
      (fun l hl hne ↦ (hlam _ (leafVec_lt_of_rounded h3 h12).2 l hl q hq' hne).trans
        (fieldFamilyParity_leafFam i hi (Or.inl h12))) h
  by_cases h22 : i ≤ 22
  · have h13 : 13 ≤ i := by omega
    have hq' : q < K.base.nP := by
      rw [← K.base.opLeafLen_eq_nP h13 h22]
      exact hq
    rw [K.leafRow_of_rounded_profile x j h13 h22] at h
    exact parity_of_round_sum_mul_ne_zero hr
      (fun l hl hne ↦ (hplam _ (leafVec_of_profile h13 h22).2.2 l hl q hq' hne).trans
        (profileFamilyParity_leafFam i hi h13 h22)) h
  by_cases h23 : i = 23
  · subst h23
    rw [K.leafRow_twentyThree x j] at h
    exact twoCos_entry_parity h
  have h26 : i = 26 := by omega
  subst h26
  have hq' : q < K.base.nA := by
    rw [← K.base.opLeafLen_eq_nA (i := 26) (Or.inr ⟨by norm_num, le_rfl⟩)]
    exact hq
  rw [K.leafRow_twentySix x j] at h
  exact parity_of_mul_sum_mul_ne_zero
    (fun l hl hne ↦ hlam 6 (by norm_num) l hl q hq' hne) h

end RowKernel

/-! ### The three expressions -/

/-- **The parity of the row `k`** at the parities `residualLeafParity` of the leaves is
`residualSlotParity k`: even slots for the radial and the polar row, odd slots for the
azimuthal row. For every `K`. -/
theorem par_velExprOf (K : ℕ) (k : Fin 3) :
    RowExpr.par residualLeafParity (velExprOf K k) = residualSlotParity k := by
  fin_cases k
  · refine (par_velExpr0_eq residualLeafParity K).trans ?_
    change (1 + (2 * K + 1)) % 2 = 0
    omega
  · refine (par_velExpr1_eq residualLeafParity K).trans ?_
    change (1 + (2 * K + 1)) % 2 = 0
    omega
  · refine (par_velExpr2_eq residualLeafParity K).trans ?_
    change (0 + (2 * K + 1)) % 2 = 1
    omega

/-- **Every sum of the expression of the row `k` adds rows of the same parity**, at the
parities `residualLeafParity` of the leaves. For every `K`. -/
theorem parity_velExprOf (K : ℕ) (k : Fin 3) :
    RowExpr.Parity residualLeafParity (velExprOf K k) := by
  fin_cases k
  · change RowExpr.Parity residualLeafParity (velExpr0 K)
    simp only [velExpr0, prodE, widenE, RowExpr.Parity, RowExpr.par,
      add_two_mul_add_one_mod_two]
    decide
  · change RowExpr.Parity residualLeafParity (velExpr1 K)
    simp only [velExpr1, prodE, prodCosE, widenE, RowExpr.Parity, RowExpr.par,
      add_two_mul_add_one_mod_two]
    decide
  · change RowExpr.Parity residualLeafParity (velExpr2 K)
    simp only [velExpr2, prodE, prodCosE, widenE, RowExpr.Parity, RowExpr.par,
      add_two_mul_add_one_mod_two]
    decide

/-- **A nonzero entry of the row `k` sits on a slot of the parity `residualSlotParity k`.**
For integer leaves whose nonzero entries below their lengths sit on the slots of the parities
`residualLeafParity`, all integer scalars, the three components and every slot. -/
theorem coeff_velExprOf_parity {L K : ℕ} {cl : ℕ → ℕ → ℤ} (z : ℕ → ℤ)
    (hc : ∀ i, ∀ q < opLeafLen L K i, cl i q ≠ 0 → q % 2 = residualLeafParity i) (k : Fin 3)
    {q : ℕ} (hq : RowExpr.coeff (opLeafLen L K) cl z (velExprOf K k) q ≠ 0) :
    q % 2 = residualSlotParity k :=
  (RowExpr.coeff_parity_of_lt z hc (velExprOf K k) (parity_velExprOf K k) hq).trans
    (par_velExprOf K k)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
