/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Sound
public import Upstream.SymLean.Numerics.SinWeightLower

/-!
# The stored sine weights of the rule with 1410 panels, from both sides

## Motivation

The row check of the eigenpair residual bounds a row sum with the exact sine weights from above
and from below. From above it needs that the stored numbers are upper bounds of the weights.
From below it needs their relative accuracy `ρ`: `(1 - ρ) · stored ≤ weight`. Which `ρ` holds
for the stored weights of the certificate of (4.65), which this certificate reads again?

## The idea

The stored number at the node `n` is `sinWeightUpper 1410 100` of the cosine words of the
table of mesh 1410. It exceeds `1410 · 2^100` times the weight by at most
`e = 2^40 + 4 · 1410` units: the table error counted twice and the `2 · 1410` roundings
(`CAS.Numerics.sinWeightUpper_sub_le_quarterSinWeight`). So `ρ = 2^-r` holds as soon as
`e · 2^r` is at most every stored number. The kernel reads the 1411 stored numbers and compares:
`r = 47` passes. The smallest stored number is the one of the node `0`,
`224760772984580857674262503`, about `0.726 · 2^88`, and `e · 2^48` is larger, so `ρ = 2^-47`
is the best power of two that this argument gives.

## Main results

* `Residual.abs_quarterSinWeight_sub_approx_cosWord` (all `P > 0`, all literals that hold
  `trigTable P 62`, all nodes): the sine weight from the cosine words of the literal is within
  `2 / (P 2^62)` of the weight.
* `Residual.sinWeightUpper_cosWord_sub_le_quarterSinWeight` (all `P > 0`, `q ≥ 63`, such
  literals, all nodes): the stored bound is at most `2^(q - 60) + 4 P` units above the weight.
* `Residual.one_sub_mul_sinWeightUpper_cosWord_le` (the same data, every `r` and every node
  whose stored bound is at least `(2^(q - 60) + 4 P) 2^r`): the relative form with `ρ = 2^-r`.
* `tables_weight_large` (one example, the tables of (4.65)): every stored weight is at least
  `(2^40 + 4 · 1410) · 2^47`; the kernel reads the 1411 numbers.
* `quarterSinWeight_le_tables_weight`, `one_sub_mul_tables_weight_le` (one example): the two
  bounds in the forms of the hypotheses `hw` and `hwl` of `EigenResidual.Assembly`, with
  `P = 1410`, `weight = tables.weight` and `ρ = 1 / 2 ^ 47`.

## Relations

The upper bound is the field `weight_le` of `Residual.tables_sound`. The lower bound is
`CAS.Numerics.sinWeightUpper_sub_le_quarterSinWeight` with `one_sub_mul_le_of_sub_le` (staged
in `Upstream/SymLean/Numerics/SinWeightLower.lean`), at the stored numbers, which are
`sinWeightUpper 1410 100 (cosWord 1410 tables.lit)` by `Residual.tables_weight_check`. The
first general lemma is the hypothesis that `Residual.quarterSinWeight_le_sinWeightUpper_cosWord`
proves inside its proof; level 8 has it for its table of mesh 1806
(`Determinant.abs_quarterSinWeight_sub_approx_betaCosWord`). The three general lemmas belong in
`ExactCert/Residual/TableRows.lean`, next to `cosWord`. `integral_inner_rawResidual_le_of_rowChecks`
and `le_integral_inner_cartesianVelocity_of_rowChecks` take the two last theorems.

## What stays open

Nothing here. SymLean's `sinWeightLower` would give a sharper `ρ` from a second table of 1411
numbers; the certificate does not need it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open CAS.Numerics CAS.Analysis

/-- **The sine weight from the cosine words of a literal.** If the literal `lit` holds
`trigTable P 62`, `P > 0`, the approximate sine weight at the node `n` with the cosines
`(cosWord P lit m - 2^63) / 2^62` is within `2 / (P 2^62)` of the sine weight. This is the
hypothesis of SymLean's upper and lower bounds of a weight from stored words. -/
theorem abs_quarterSinWeight_sub_approx_cosWord {P lit : ℕ} (hP : 0 < P)
    (hwords : ∀ k : Fin (4 * P + 1),
      pairedWordEntry (Binary64WordTree.ofPacked 64 (2 * (4 * P + 1)) lit) k = trigTable P 62 k)
    (n : ℕ) :
    |quarterSinWeight P n -
        quarterSinWeightApprox P n (fun m ↦ ((cosWord P lit m : ℝ) - 2 ^ 63) / 2 ^ 62)| ≤
      2 / (P * 2 ^ 62) := by
  have h := abs_quarterSinWeight_sub_pairedWordEntry_le (N := P) (p := 62) hP hwords n
  convert h using 4
  · funext m
    rw [pairedWordEntry_ofPacked, signedSlot, slotBias_succ, cosWord]
    norm_num

/-- **The stored bound of a sine weight from below.** If the literal `lit` holds
`trigTable P 62`, `P > 0` and `q ≥ 63`, then `sinWeightUpper P q` of the cosine words exceeds
`P 2^q` times the sine weight of the node `n` by at most `2^(q - 60) + 4 P`. -/
theorem sinWeightUpper_cosWord_sub_le_quarterSinWeight {P lit q : ℕ} (hP : 0 < P) (hq : 63 ≤ q)
    (hwords : ∀ k : Fin (4 * P + 1),
      pairedWordEntry (Binary64WordTree.ofPacked 64 (2 * (4 * P + 1)) lit) k = trigTable P 62 k)
    (n : ℕ) :
    ((sinWeightUpper P q (cosWord P lit) n : ℝ) - (2 ^ (q - 60) + 4 * P)) / (P * 2 ^ q) ≤
      quarterSinWeight P n :=
  sinWeightUpper_sub_le_quarterSinWeight P q hP hq (cosWord P lit) n
    (abs_quarterSinWeight_sub_approx_cosWord hP hwords n)

/-- **The relative accuracy of a stored sine weight.** If the literal `lit` holds
`trigTable P 62`, `P > 0`, `q ≥ 63`, and the stored bound `sinWeightUpper P q` of the node `n`
is at least `(2^(q - 60) + 4 P) 2^r`, then `(1 - 2^-r)` times the stored bound over `P 2^q` is
at most the sine weight of the node. -/
theorem one_sub_mul_sinWeightUpper_cosWord_le {P lit q : ℕ} (hP : 0 < P) (hq : 63 ≤ q)
    (hwords : ∀ k : Fin (4 * P + 1),
      pairedWordEntry (Binary64WordTree.ofPacked 64 (2 * (4 * P + 1)) lit) k = trigTable P 62 k)
    (r n : ℕ) (hbig : (2 ^ (q - 60) + 4 * P) * 2 ^ r ≤ sinWeightUpper P q (cosWord P lit) n) :
    (1 - 1 / 2 ^ r) * ((sinWeightUpper P q (cosWord P lit) n : ℝ) / (P * 2 ^ q)) ≤
      quarterSinWeight P n := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hK : (0 : ℝ) < (P : ℝ) * 2 ^ q := by positivity
  have hb : (2 ^ (q - 60) + 4 * (P : ℝ)) * 2 ^ r ≤
      (sinWeightUpper P q (cosWord P lit) n : ℝ) := by
    exact_mod_cast hbig
  refine one_sub_mul_le_of_sub_le hK
    (sinWeightUpper_cosWord_sub_le_quarterSinWeight hP hq hwords n) ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hb

end NavierStokes.Nonuniqueness.Exact.Residual

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics CAS.Analysis NavierStokes.Nonuniqueness.Exact.Residual

/-- **The stored sine weights are not small.** Each of the 1411 stored weights of the tables of
(4.65) is at least `(2^(100 - 60) + 4 · 1410) · 2^47`: the bound of the excess of a stored
weight, times `2^47`. The kernel reads the 1411 numbers and compares. With `2^48` the test
fails at the node `0`. -/
theorem tables_weight_large :
    natAll 1411 (fun n ↦ Nat.ble ((2 ^ (100 - 60) + 4 * 1410) * 2 ^ 47) (tables.weight n)) =
      true := by
  cega

/-- **The stored sine weights from above**, in the form of the hypothesis `hw` of
`EigenResidual.Assembly`: for every node `n ≤ 1410` the sine weight is at most
`tables.weight n / (1410 · 2^100)`. -/
theorem quarterSinWeight_le_tables_weight : ∀ n < 1410 + 1,
    quarterSinWeight 1410 n ≤ (tables.weight n : ℝ) / ((1410 : ℕ) * 2 ^ 100) :=
  tables_sound.weight_le

/-- **The stored sine weights from below**, in the form of the hypothesis `hwl` of
`EigenResidual.Assembly` with `ρ = 2^-47`: for every node `n ≤ 1410`,
`(1 - 2^-47) · tables.weight n / (1410 · 2^100)` is at most the sine weight. -/
theorem one_sub_mul_tables_weight_le : ∀ n < 1410 + 1,
    (1 - 1 / 2 ^ 47) * ((tables.weight n : ℝ) / ((1410 : ℕ) * 2 ^ 100)) ≤
      quarterSinWeight 1410 n := by
  intro n hn
  have hw : tables.weight n = sinWeightUpper 1410 100 (cosWord 1410 tables.lit) n :=
    tables_weight_check ⟨n, hn⟩
  have hbig : (2 ^ (100 - 60) + 4 * 1410) * 2 ^ 47 ≤ tables.weight n :=
    Nat.le_of_ble_eq_true (natAll_spec tables_weight_large hn)
  rw [hw] at hbig ⊢
  exact one_sub_mul_sinWeightUpper_cosWord_le (by norm_num) (by norm_num) tables_sound.table
    47 n hbig

end NavierStokes.Nonuniqueness.Exact.EigenResidual
