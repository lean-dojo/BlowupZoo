/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallError
public import NavierStokes.Nonuniqueness.Exact.Forcing.RuleTotals

/-!
# The Gram matrix on the ball of the fields `Q ψ̄_a + P_a` from the total of the node family

## Motivation

The node family of the fields `P_a + Q ψ̄_a` of the certificate of (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) ends in a total `T`, one natural number. From which facts about `T`,
each a check that the kernel can run, does it follow that the entries of the Gram matrix on the
ball of radius `32` are within `3.1 · 10⁻¹⁰` of the rational numbers read from `T`?

## The idea

Five facts are used. The flags and the table tests of all nodes pass, so the statement of the
kernel holds at every node and the rule gives each entry within an error that depends on the
two diagonal entries (`abs_integral_ball_inversePairing_sub_le_of_flags`). `T` is the weighted
sum of the pair rows, so its signed slots are the sums that the rule reads. The slots of the
parts that multiply `π / 2` are `0`, so the value of a pair is a rational number. The diagonal
slots are at most `2 ^ 144` on the grid `2 ^ (-168)`, that is `2 ^ (-24) < 10⁻⁷`, which bounds
the error by `3.1 · 10⁻¹⁰` (`inverseBall_error_le`). The kernel has the pairs `a ≤ b`; the matrix
is symmetric.

## Main results

All for one example, the November data and the stored table, and every number `T` with the
facts.

* `inverseBall_slot`: the signed slots of `T` are the weighted pair sums of the outputs
  `inverseBallOut`.
* `inverseBallValue_eq_slot`: the value of a pair `a ≤ b` is its rational slot over `2 ^ 168`.
* `inverseBallGramQ T i j`: the rational entry read from `T`; `inverseBallGramQ_comm`.
* `inverseBall_gram_enclosure` (`a ≤ b`), `inverseBall_gram_enclosure_all`
  (all `i`, `j`): the entry is within `3.1 · 10⁻¹⁰` of `inverseBallGramQ T i j`.
* `inverseBall_hG_of_total` (all `i`, `j`): the same in the form of the hypothesis `hG` of
  `even_residual_le_of_tables`, with `G = inverseBallGramQ T` and `η = 3.1 · 10⁻¹⁰`.

## Relations

`abs_integral_ball_inversePairing_sub_le_of_flags` (`BallEntries.lean`), `inverseBall_error_le`
(`BallError.lean`), `Forcing.totalSlot_eq_tabPairSum_of_panels`,
`Forcing.two_mul_pairIdx_add_one_lt` (`Forcing/RuleTotals.lean`),
`Forcing.tabGramValue_eq_of_pi_sum_eq_zero` (`Forcing/GramTableRule.lean`),
`inversePairing_comm` (`BallAssembly.lean`). The twin for the fields `Q ψ̄_a` is
`Forcing/EvenQEnclosure.lean` (`evenQ_slot`, `evenQValue_eq_slot`, `evenQ_gram_enclosure`).
`ExactCert/InverseResidualBall/Bound.lean` applies the statements to the total
`inverseBallTotalLit` of the family.

## What stays open

The five facts are hypotheses here: they are the kernel checks of the node family and of its
total. The matrix `inverseBallGram` of `BallAssembly.lean`, read from the sums of the slots with
both parts, equals `inverseBallGramQ T` under the facts; this identity is not stated.
-/

@[expose] public noncomputable section

open MeasureTheory Real CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (pairIdx tabPairSum)
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- **The slots of a total of the ball family.** If `T` is the sum of the `40` panel sums plus
the bias, its signed slot `k < 342` is the weighted sum `tabPairSum inverseBallOut k` of the
slots `k` of the node outputs. -/
theorem inverseBall_slot {T : ℕ}
    (hT : (T : ℤ) = (∑ p ∈ Finset.range 40, inverseBallPanelSum p) + zBias 256 342) {k : ℕ}
    (hk : k < 342) : signedSlot 256 k T = tabPairSum inverseBallOut k :=
  totalSlot_eq_tabPairSum_of_panels (by norm_num) inverseBallOut inverseBallPanelSum
    (fun p _ ↦ by rw [inverseBallPanelSum]) hT hk

/-- **The value of a pair is its rational slot.** If the slots of the parts that multiply
`π / 2` vanish in `T`, the value of the pair `a ≤ b` is the signed slot `2 pairIdx 18 a b` of `T`
over `2 ^ 168`. -/
theorem inverseBallValue_eq_slot {T : ℕ}
    (hT : (T : ℤ) = (∑ p ∈ Finset.range 40, inverseBallPanelSum p) + zBias 256 342)
    (hP : ∀ k < 171, signedSlot 256 (2 * k + 1) T = 0) {a b : Fin 18} (hab : a ≤ b) :
    tabGramValue 18 inverseBallOut a b =
      (signedSlot 256 (2 * pairIdx 18 a b) T : ℝ) / 2 ^ 168 := by
  have hlt := two_mul_pairIdx_add_one_lt (m := 18) (show (a : ℕ) ≤ b from hab) b.isLt
  have h0 : tabPairSum inverseBallOut (2 * pairIdx 18 a b + 1) = 0 := by
    rw [← inverseBall_slot hT (by omega)]
    exact hP _ (by omega)
  rw [tabGramValue_eq_of_pi_sum_eq_zero h0, inverseBall_slot hT (by omega)]

/-- **The entry `(i, j)` of the Gram matrix on the ball of the fields `P_c + Q ψ̄_c` as a
rational number read from a total `T` of the node family**: the rational part of the pair
`(min i j, max i j)`, in signed slots of `256` bits on the grid `2 ^ (-168)`. -/
def inverseBallGramQ (T : ℕ) (i j : Fin 18) : ℚ :=
  (signedSlot 256 (2 * pairIdx 18 (min i j) (max i j)) T : ℚ) / 2 ^ 168

/-- The rational matrix read from a total is symmetric. -/
theorem inverseBallGramQ_comm (T : ℕ) (i j : Fin 18) :
    inverseBallGramQ T i j = inverseBallGramQ T j i := by
  unfold inverseBallGramQ
  rw [min_comm, max_comm]

/-- **The Gram entries on the ball of the fields `P_a + Q ψ̄_a` at the numbers read from a
total.** Let the flag of the kernel be `1` and the test of the table sums pass at all `1280`
nodes, let `T` be the sum of the `40` panel sums plus the bias, let the slots of `T` of the
parts that multiply `π / 2` vanish and let its diagonal slots be at most `2 ^ 144`. Then for
`a ≤ b` the integral over the ball of `inversePairing a b` is within `3.1 · 10⁻¹⁰` of the rational
number `inverseBallGramQ T a b`. -/
theorem inverseBall_gram_enclosure {T : ℕ}
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true)
    (hT : (T : ℤ) = (∑ p ∈ Finset.range 40, inverseBallPanelSum p) + zBias 256 342)
    (hP : ∀ k < 171, signedSlot 256 (2 * k + 1) T = 0)
    (hdiag : ∀ a : Fin 18, signedSlot 256 (2 * pairIdx 18 a a) T ≤ 2 ^ 144)
    {a b : Fin 18} (hab : a ≤ b) :
    |(∫ y in Metric.ball (0 : ℝ^3) 32, inversePairing a b y) - (inverseBallGramQ T a b : ℝ)| ≤
      31 / 10 ^ 11 := by
  have hrule := abs_integral_ball_inversePairing_sub_le_of_flags hflags habs hab
  -- the diagonal values
  have hV : ∀ c : Fin 18, tabGramValue 18 inverseBallOut c c ≤ 1 / 10 ^ 7 := fun c ↦ by
    rw [inverseBallValue_eq_slot hT hP (le_refl c), div_le_iff₀ (by positivity)]
    have h : (signedSlot 256 (2 * pairIdx 18 c c) T : ℝ) ≤ 2 ^ 144 := by
      exact_mod_cast hdiag c
    exact h.trans (by norm_num)
  -- the value of the pair is the rational entry
  have hcen : tabGramValue 18 inverseBallOut a b = (inverseBallGramQ T a b : ℝ) := by
    rw [inverseBallValue_eq_slot hT hP hab]
    unfold inverseBallGramQ
    rw [min_eq_left (show (a : ℕ) ≤ b from hab), max_eq_right (show (a : ℕ) ≤ b from hab),
      Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [hcen] at hrule
  exact hrule.trans (inverseBall_error_le (hV a) (hV b))

/-- **The Gram matrix on the ball of the fields `P_a + Q ψ̄_a` at the numbers read from a
total, for all pairs.** Under the hypotheses of `inverseBall_gram_enclosure`, for all `i`, `j`
the integral over the ball of `inversePairing i j` is within `3.1 · 10⁻¹⁰` of
`inverseBallGramQ T i j`. -/
theorem inverseBall_gram_enclosure_all {T : ℕ}
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true)
    (hT : (T : ℤ) = (∑ p ∈ Finset.range 40, inverseBallPanelSum p) + zBias 256 342)
    (hP : ∀ k < 171, signedSlot 256 (2 * k + 1) T = 0)
    (hdiag : ∀ a : Fin 18, signedSlot 256 (2 * pairIdx 18 a a) T ≤ 2 ^ 144) (i j : Fin 18) :
    |(∫ y in Metric.ball (0 : ℝ^3) 32, inversePairing i j y) - (inverseBallGramQ T i j : ℝ)| ≤
      31 / 10 ^ 11 := by
  rcases le_total i j with hij | hij
  · exact inverseBall_gram_enclosure hflags habs hT hP hdiag hij
  · have h := inverseBall_gram_enclosure hflags habs hT hP hdiag hij
    rw [inverseBallGramQ_comm T i j]
    simpa only [inversePairing_comm i j] using h

/-- **The hypothesis `hG` of `even_residual_le_of_tables` from a total of the node family**, with
the tables `inverseTable`, the matrix `G = inverseBallGramQ T` and the error `η = 3.1 · 10⁻¹⁰`: for
all `i`, `j` the integral over the ball of the pairing of `P_i + Q ψ̄_i` and `P_j + Q ψ̄_j` is
within `3.1 · 10⁻¹⁰` of `inverseBallGramQ T i j`. -/
theorem inverseBall_hG_of_total {T : ℕ}
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true)
    (hT : (T : ℤ) = (∑ p ∈ Finset.range 40, inverseBallPanelSum p) + zBias 256 342)
    (hP : ∀ k < 171, signedSlot 256 (2 * k + 1) T = 0)
    (hdiag : ∀ a : Fin 18, signedSlot 256 (2 * pairIdx 18 a a) T ≤ 2 ^ 144) (i j : Fin 18) :
    |(∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪tableField 22 (inverseTable i) y + Q y (psiEven i y),
          tableField 22 (inverseTable j) y + Q y (psiEven j y)⟫) -
        (inverseBallGramQ T i j : ℝ)| ≤ 31 / 10 ^ 11 :=
  inverseBall_gram_enclosure_all hflags habs hT hP hdiag i j

end NavierStokes.Nonuniqueness.Exact.November
