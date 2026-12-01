/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitNodes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionCertificate
public import Upstream.SymLean.Numerics.SinWeightLower
public import Upstream.SymLean.Numerics.TrapezoidWeightBounds

/-!
# The three weights of the split form: closed forms and enclosures from stored words

## Motivation

The energy of the operator part of a residual less a table field is `4π s³` times a sum over the
rows `β_i` of three forms with the weights `splitTau`, `splitPress 1`, `splitMix 1`
(`OperatorRowForms.lean`), for (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43). The
three sums cancel to many digits. What are the weights exactly, and between which numbers that a
kernel can compute do they lie?

## The idea

The first weight is a trapezoid weight, `π d_i / (4 Nn)` with `d_i = 1` at the two ends and `2`
inside. The second is the first times `cos² β_i`. The third is the weight of the sine rule at
the reversed node `Nn - i`: a finite cosine sum with the moments `1 / (1 - 4k²)`, which SymLean
bounds above by a natural number `sinWeightUpper` computed from stored cosine words, and which
this tree bounds below by the same number less `2^(q-60) + 4 Nn` units. For sound words of the
mesh (level 8's `WordsSound`) the stored cosines are within `2^-62` of the exact ones, which is
the hypothesis of both bounds.

## Main results

* `abs_quarterSinWeight_sub_approx_of_wordsSound`, `quarterSinWeight_mem_of_wordsSound` (scope:
  all meshes `N > 0` with sound words, all `q ≥ 63`, all nodes): both sides of a sine weight
  from the one number `sinWeightUpper N q (cosWord N lit) n`.
* `splitTau_eq`, `splitPress_one_eq`, `splitMix_one_eq` (scope: all `Nn`, all rows): the closed
  forms of the three weights.
* `splitTau_mem` (scope: all `Nn`, all rows), `splitMix_one_mem_of_wordsSound` (scope: all
  meshes `Nn > 0` with sound words, all `q ≥ 63`, all rows): the enclosures of the first and of
  the third weight.

## Relations

Uses `Determinant.splitTau`, `splitPress`, `splitMix`, `betaNode`
(`Determinant/ResidualSplitNodes.lean`); `FiniteRank.WordsSound`
(`Profile/FiniteRank/FactorNodes.lean`), `cosWord`, `abs_cos_sub_cosWord`
(`Profile/FiniteRank/InteractionCertificate.lean`); SymLean's `quarterSinWeight_le_sinWeightUpper`,
`abs_quarterSinWeight_sub_quarterSinWeightApprox_le`; `sinWeightUpper_sub_le_quarterSinWeight`
(`Upstream/SymLean/Numerics/SinWeightLower.lean`); `quarterTrapezoidWeight_eq_pi_mul`,
`quarterTrapezoidWeight_mem` (`Upstream/SymLean/Numerics/TrapezoidWeightBounds.lean`). Level 8's
`Determinant.betaWeightLower_le_quarterSinWeight` and `quarterSinWeight_le_betaWeightUpper`
(`Determinant/BetaSinWeights.lean`) are the two sides for the mesh `1806` with a second stored
row for the lower side. `Exact.Residual.quarterSinWeight_le_sinWeightUpper_cosWord`
(`ExactCert/Residual/TableRows.lean`) is the upper side for a literal that holds `trigTable`.

## What stays open

The enclosure of `cos (betaNode Nn i)` for the second weight is level 8's `abs_cos_sub_cosWord`
and is not restated. A stored row of the numbers `sinWeightUpper` for the mesh of the rows, with
its kernel check, is not here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Analysis CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound cosWord abs_cos_sub_cosWord)
open NavierStokes.Nonuniqueness.Determinant (betaNode splitTau splitPress splitMix)

/-! ### The sine weights from sound words -/

/-- **The sine weight computed from sound cosine words.** For a mesh `N > 0` with sound words,
the approximate sine weight with the cosines `(cosWord N lit m - 2^63) / 2^62` is within
`2 / (N 2^62)` of the sine weight, at every node. This is the hypothesis of SymLean's bounds of
the sine weights. -/
theorem abs_quarterSinWeight_sub_approx_of_wordsSound {N lit : ℕ} (hN : 0 < N)
    (h : WordsSound N lit) (n : ℕ) :
    |quarterSinWeight N n -
        quarterSinWeightApprox N n (fun m ↦ ((cosWord N lit m : ℝ) - 2 ^ 63) / 2 ^ 62)| ≤
      2 / (N * 2 ^ 62) := by
  have hc : ∀ m : ℕ, |((cosWord N lit m : ℝ) - 2 ^ 63) / 2 ^ 62 -
      Real.cos (m * Real.pi / (2 * N))| ≤ 1 / 2 ^ 62 := fun m ↦ by
    have hm := abs_cos_sub_cosWord hN h m
    rw [abs_sub_comm] at hm
    push_cast at hm
    have e63 : (2 : ℝ) ^ 63 = 9223372036854775808 := by norm_num
    rw [e63]
    exact hm
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine (abs_quarterSinWeight_sub_quarterSinWeightApprox_le hN n hc).trans_eq ?_
  field_simp

/-- **Both sides of a sine weight from one stored number.** For a mesh `N > 0` with sound words,
`q ≥ 63` and every node `n`: with `U = sinWeightUpper N q (cosWord N lit) n`,
`(U - (2^(q-60) + 4N)) / (N 2^q) ≤ quarterSinWeight N n ≤ U / (N 2^q)`. -/
theorem quarterSinWeight_mem_of_wordsSound {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit)
    {q : ℕ} (hq : 63 ≤ q) (n : ℕ) :
    ((sinWeightUpper N q (cosWord N lit) n : ℝ) - (2 ^ (q - 60) + 4 * N)) / (N * 2 ^ q) ≤
        quarterSinWeight N n ∧
      quarterSinWeight N n ≤ (sinWeightUpper N q (cosWord N lit) n : ℝ) / (N * 2 ^ q) :=
  ⟨sinWeightUpper_sub_le_quarterSinWeight N q hN hq (cosWord N lit) n
      (abs_quarterSinWeight_sub_approx_of_wordsSound hN h n),
    quarterSinWeight_le_sinWeightUpper N q hN hq (cosWord N lit) n
      (abs_quarterSinWeight_sub_approx_of_wordsSound hN h n)⟩

/-! ### The three weights of the split form -/

/-- The first weight of the row `i` is `π d_i / (4 Nn)`, with `d_i = 1` at the two ends and `2`
inside. -/
theorem splitTau_eq (Nn : ℕ) (i : Fin (Nn + 1)) :
    splitTau Nn i = Real.pi * (trapezoidDouble Nn i : ℝ) / (4 * Nn) := by
  rw [splitTau, quarterTrapezoidWeight_eq_pi_mul]

/-- The first weight of the row `i` between two rational numbers, from the twenty decimals of
`π`. -/
theorem splitTau_mem (Nn : ℕ) (i : Fin (Nn + 1)) :
    3.14159265358979323846 * (trapezoidDouble Nn i : ℝ) / (4 * Nn) ≤ splitTau Nn i ∧
      splitTau Nn i ≤ 3.14159265358979323847 * (trapezoidDouble Nn i : ℝ) / (4 * Nn) := by
  rw [splitTau]
  exact quarterTrapezoidWeight_mem Nn i

/-- The second weight of the row `i`, with the factor `μ = 1` of the pressure, is the first
weight times `cos² β_i`. -/
theorem splitPress_one_eq (Nn : ℕ) (i : Fin (Nn + 1)) :
    splitPress 1 Nn i =
      Real.pi * (trapezoidDouble Nn i : ℝ) / (4 * Nn) * Real.cos (betaNode Nn i) ^ 2 := by
  rw [splitPress, quarterTrapezoidWeight_eq_pi_mul, one_pow, one_mul]

/-- The third weight of the row `i`, with the factor `μ = 1` of the pressure, is the weight of
the sine rule at the reversed node `Nn - i`. -/
theorem splitMix_one_eq (Nn : ℕ) (i : Fin (Nn + 1)) :
    splitMix 1 Nn i = quarterSinWeight Nn (Nn - i) := by
  rw [splitMix, one_mul]

/-- **Both sides of the third weight from one stored number.** For a mesh `Nn > 0` with sound
words, `q ≥ 63` and every row `i`: with `U = sinWeightUpper Nn q (cosWord Nn lit) (Nn - i)`,
`(U - (2^(q-60) + 4 Nn)) / (Nn 2^q) ≤ splitMix 1 Nn i ≤ U / (Nn 2^q)`. -/
theorem splitMix_one_mem_of_wordsSound {Nn lit : ℕ} (hN : 0 < Nn) (h : WordsSound Nn lit)
    {q : ℕ} (hq : 63 ≤ q) (i : Fin (Nn + 1)) :
    ((sinWeightUpper Nn q (cosWord Nn lit) (Nn - i) : ℝ) - (2 ^ (q - 60) + 4 * Nn)) /
          (Nn * 2 ^ q) ≤ splitMix 1 Nn i ∧
      splitMix 1 Nn i ≤ (sinWeightUpper Nn q (cosWord Nn lit) (Nn - i) : ℝ) / (Nn * 2 ^ q) := by
  rw [splitMix_one_eq]
  exact quarterSinWeight_mem_of_wordsSound hN h hq (Nn - i)

end NavierStokes.Nonuniqueness.Exact.InverseResidual
