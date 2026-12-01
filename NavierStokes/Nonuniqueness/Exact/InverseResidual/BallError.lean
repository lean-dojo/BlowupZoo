/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallEntries

/-!
# The error of the entries of the Gram matrix on the ball of the fields `Q ψ̄_a + P_a`

## Motivation

The entries of the Gram matrix on the ball of the fields `P_a + Q ψ̄_a` of the certificate of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) are read from the node family up to
`tabGramErrorOf δ inverseBallRE inverseBallRho G_aa G_bb + 2π / 2 ^ 38`
(`abs_integral_ball_sub_inverseBallGram_le_of_flags`). How large is this error, as a number?

## The idea

The error function is monotone in its five arguments and has a bound without square roots.
The rounding `inverseBallRE` of the pairings is at most `2.57 · 10⁻¹⁴` and the pointwise error
`inverseBallRho` of the rows at most `8 · 10⁻¹²`. The diagonal values are squares of norms of
residuals, so they are small: for diagonal values at most `10⁻⁷` the error is at most
`3.1 · 10⁻¹⁰`, of which `2.8 · 10⁻¹⁰` is the rounding of the pairings (the cap `2⁻⁵` of the row
sums of the kernel) and `2.3 · 10⁻¹¹` the remainder of the radial rule.

## Main results

* `Forcing.tabGramErrorOf_mono`, `Forcing.tabGramErrorOf_le_of_sq_le` (all arguments): the
  error function is monotone, and at most `(RE + 6 ρ²) S + 525 ρ s + δ` when `s²` bounds
  `V + δ + RE S` for the two diagonal values.
* `inverseBallRE_le`, `inverseBallRho_le` (one example): the two errors of the node.
* `inverseBall_error_le` (one example, all diagonal values at most `10⁻⁷`): the error is at
  most `3.1 · 10⁻¹⁰`.
* `abs_integral_ball_sub_inverseBallGram_le_of_diag` (one example, conditional on the flags and
  the table tests of the node family and on the bound `10⁻⁷` of the diagonal values): every
  entry of the Gram matrix is within `3.1 · 10⁻¹⁰` of `inverseBallGram i j`.

## Relations

`Forcing.tabGramErrorOf`, `Forcing.tabGramError_eq_tabGramErrorOf` (`Forcing/BallPairRule.lean`);
`Forcing.tabGramError_mono` and `Forcing.tabGramError_le_of_sq_le`
(`Forcing/GramTableRule.lean`) are the cases of the rounding `1280 · 2 ^ 24 / 2 ^ 65`, linked by
two `example`s. `inverseBallRE`, `inverseBallRho` (`BallNode.lean`); `qRowsError_le`,
`evenRowError_le`; the twin for the fields `Q ψ̄_a` is `evenQ_error_le`
(`Forcing/EvenQEnclosure.lean`), with `evenQRE_le`, `evenQRho_le` (`Forcing/EvenQNode.lean`).

## What stays open

The bound `10⁻⁷` of the diagonal values `tabGramValue 18 inverseBallOut c c` is a hypothesis:
it has to be read from the total of the node family, as `evenQ_gram_enclosure` does for the
family of `Q ψ̄_a` (float values of the diagonal, from the mirror of the kernel, not proved:
the largest is `2.8 · 10⁻⁸`, for the field `0`). The flags and the table tests are hypotheses.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (tableRowErr tableRoundErr qRowsError qRowsError_le
  qRowsError_nonneg)
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The error of a pair is monotone in its five arguments**, for `ρ ≥ 0`. -/
theorem tabGramErrorOf_mono {δ δ' RE RE' ρ ρ' Va Va' Vb Vb' : ℝ} (hδ : δ ≤ δ') (hRE : RE ≤ RE')
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ') (ha : Va ≤ Va') (hb : Vb ≤ Vb') :
    tabGramErrorOf δ RE ρ Va Vb ≤ tabGramErrorOf δ' RE' ρ' Va' Vb' := by
  have hS : (0 : ℝ) ≤ 10923 + 1280 / 2 ^ 65 := by positivity
  have h1 : (RE + 6 * ρ ^ 2) * (10923 + 1280 / 2 ^ 65) ≤
      (RE' + 6 * ρ' ^ 2) * (10923 + 1280 / 2 ^ 65) :=
    mul_le_mul_of_nonneg_right (add_le_add hRE (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ0 hρ 2) (by norm_num))) hS
  have h2 : √6 * ρ * √(10923 + 1280 / 2 ^ 65) ≤ √6 * ρ' * √(10923 + 1280 / 2 ^ 65) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (Real.sqrt_nonneg 6))
      (Real.sqrt_nonneg _)
  have h3 : √(Va + δ + RE * (10923 + 1280 / 2 ^ 65)) +
      √(Vb + δ + RE * (10923 + 1280 / 2 ^ 65)) ≤
      √(Va' + δ' + RE' * (10923 + 1280 / 2 ^ 65)) +
        √(Vb' + δ' + RE' * (10923 + 1280 / 2 ^ 65)) :=
    add_le_add
      (Real.sqrt_le_sqrt (add_le_add (add_le_add ha hδ)
        (mul_le_mul_of_nonneg_right hRE hS)))
      (Real.sqrt_le_sqrt (add_le_add (add_le_add hb hδ)
        (mul_le_mul_of_nonneg_right hRE hS)))
  have h4 : 0 ≤ √6 * ρ' * √(10923 + 1280 / 2 ^ 65) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 6) (hρ0.trans hρ)) (Real.sqrt_nonneg _)
  unfold tabGramErrorOf
  exact add_le_add (add_le_add h1 (mul_le_mul h2 h3
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h4)) hδ

/-- **A bound of the error of a pair without square roots.** If `s ≥ 0` and `s²` is at least
`V + δ + RE S` for both diagonal values, then
`tabGramErrorOf δ RE ρ Va Vb ≤ (RE + 6 ρ²) S + 525 ρ s + δ`, by `√6 ≤ 5 / 2` and `√S ≤ 105`. -/
theorem tabGramErrorOf_le_of_sq_le {δ RE ρ Va Vb s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (ha : Va + δ + RE * (10923 + 1280 / 2 ^ 65) ≤ s ^ 2)
    (hb : Vb + δ + RE * (10923 + 1280 / 2 ^ 65) ≤ s ^ 2) :
    tabGramErrorOf δ RE ρ Va Vb ≤
      (RE + 6 * ρ ^ 2) * (10923 + 1280 / 2 ^ 65) + 525 * ρ * s + δ := by
  have h6 : √6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hS : √(10923 + 1280 / 2 ^ 65 : ℝ) ≤ 105 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsa : √(Va + δ + RE * (10923 + 1280 / 2 ^ 65)) ≤ s :=
    (Real.sqrt_le_left hs).mpr ha
  have hsb : √(Vb + δ + RE * (10923 + 1280 / 2 ^ 65)) ≤ s :=
    (Real.sqrt_le_left hs).mpr hb
  have h1 : √6 * ρ * √(10923 + 1280 / 2 ^ 65) ≤ 5 / 2 * ρ * 105 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h6 hρ) hS (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hρ)
  have h2 := mul_le_mul h1 (add_le_add hsa hsb)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hρ) (by norm_num))
  unfold tabGramErrorOf
  refine (add_le_add (add_le_add le_rfl h2) le_rfl).trans (le_of_eq ?_)
  ring

/-- `tabGramError_mono` is the case of the rounding `1280 · 2 ^ 24 / 2 ^ 65` of
`tabGramErrorOf_mono`. The type is that of the older theorem. -/
example : type_of% @tabGramError_mono := by
  intro RE RE' ρ ρ' Va Va' Vb Vb' hRE hρ0 hρ ha hb
  exact tabGramErrorOf_mono (δ := 1280 * 2 ^ 24 / 2 ^ 65) (δ' := 1280 * 2 ^ 24 / 2 ^ 65) le_rfl
    hRE hρ0 hρ ha hb

/-- `tabGramError_le_of_sq_le` is the case of the rounding `1280 · 2 ^ 24 / 2 ^ 65` of
`tabGramErrorOf_le_of_sq_le`. The type is that of the older theorem. -/
example : type_of% @tabGramError_le_of_sq_le := by
  intro RE ρ Va Vb s hρ hs ha hb
  exact tabGramErrorOf_le_of_sq_le (δ := 1280 * 2 ^ 24 / 2 ^ 65) hρ hs ha hb

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The rounding of the pairings of the kernel of the fields `Q ψ̄_a + P_a` is at most
`2.57 · 10⁻¹⁴`. -/
theorem inverseBallRE_le : inverseBallRE ≤ 257 / 10 ^ 16 := by
  unfold inverseBallRE tableRoundErr
  norm_num

/-- The pointwise error of the rows of a field `Q ψ̄_a + P_a` at a node is at most
`8 · 10⁻¹²`. -/
theorem inverseBallRho_le : inverseBallRho ≤ 8 / 10 ^ 12 := by
  have h1 := qRowsError_le
  have h2 := evenRowError_le
  have h1' := qRowsError_nonneg
  have h2' := evenRowError_nonneg
  have hs : √(2 * π) ≤ 251 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hpi := pi_lt_d2
    norm_num
    linarith
  unfold inverseBallRho tableRowErr
  have a1 : qRowsError * (1 / 2) ≤ 8 / 10 ^ 14 * (1 / 2) := by nlinarith
  have a2 : 3 * (12 + qRowsError) * evenRowError ≤ 3 * (12 + 8 / 10 ^ 14) * (12 / 10 ^ 14) :=
    mul_le_mul (by linarith) h2 h2' (by positivity)
  have a3 : (799 : ℝ) / 2 ^ 56 + (16 + 150 / 2 ^ 47) / 2 ^ 60 ≤ 12 / 10 ^ 15 := by norm_num
  have a4 : √(2 * π) * (150 / 2 ^ 47) ≤ 251 / 100 * (150 / 2 ^ 47) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have a5 : (3 : ℝ) * (12 + 8 / 10 ^ 14) * (12 / 10 ^ 14) + 8 / 10 ^ 14 * (1 / 2) +
      12 / 10 ^ 15 + 251 / 100 * (150 / 2 ^ 47) ≤ 8 / 10 ^ 12 := by norm_num
  linarith

/-- **The error of an entry of the Gram matrix on the ball of the fields `P_a + Q ψ̄_a`.** For
diagonal values at most `10⁻⁷` the error of `abs_integral_ball_inversePairing_sub_le_of_flags`
is at most `3.1 · 10⁻¹⁰`. -/
theorem inverseBall_error_le {Va Vb : ℝ} (ha : Va ≤ 1 / 10 ^ 7) (hb : Vb ≤ 1 / 10 ^ 7) :
    tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
        inverseBallRho Va Vb + 2 * π * (1 / 2 ^ 38) ≤ 31 / 10 ^ 11 := by
  have hRE := inverseBallRE_le
  have hδ : 1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65 ≤ 1 / 10 ^ 18 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hRE)
      (by norm_num)) (by positivity)).trans (by norm_num)
  have h1 := tabGramErrorOf_mono hδ hRE inverseBallRho_nonneg inverseBallRho_le ha hb
  have h2 := tabGramErrorOf_le_of_sq_le (δ := 1 / 10 ^ 18) (RE := 257 / 10 ^ 16)
    (ρ := 8 / 10 ^ 12) (Va := 1 / 10 ^ 7) (Vb := 1 / 10 ^ 7) (s := 4 / 10 ^ 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hπ := pi_lt_d2
  have h3 : 2 * π * (1 / 2 ^ 38 : ℝ) ≤ 2 * 3.15 * (1 / 2 ^ 38) := by nlinarith
  have h4 : ((257 : ℝ) / 10 ^ 16 + 6 * (8 / 10 ^ 12) ^ 2) * (10923 + 1280 / 2 ^ 65) +
      525 * (8 / 10 ^ 12) * (4 / 10 ^ 4) + 1 / 10 ^ 18 + 2 * 3.15 * (1 / 2 ^ 38) ≤
      31 / 10 ^ 11 := by norm_num
  linarith

/-- **The Gram matrix on the ball of the fields `P_a + Q ψ̄_a` within `3.1 · 10⁻¹⁰`.** If the
flag of the kernel is `1` and the test of the table sums passes at all `1280` nodes, and the
diagonal values of the node family are at most `10⁻⁷`, then for all `i`, `j` the integral over
the ball of the pairing of `P_i + Q ψ̄_i` and `P_j + Q ψ̄_j` is within `3.1 · 10⁻¹⁰` of
`inverseBallGram i j`. This is the hypothesis `hG` of `even_residual_le_of_tables` with the constant
error `3.1 · 10⁻¹⁰`. -/
theorem abs_integral_ball_sub_inverseBallGram_le_of_diag
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true)
    (hdiag : ∀ c : Fin 18, tabGramValue 18 inverseBallOut c c ≤ 1 / 10 ^ 7) (i j : Fin 18) :
    |(∫ y in ball (0 : ℝ^3) 32,
        ⟪tableField 22 (inverseTable i) y + Q y (psiEven i y),
          tableField 22 (inverseTable j) y + Q y (psiEven j y)⟫) - inverseBallGram i j| ≤
      31 / 10 ^ 11 :=
  (abs_integral_ball_sub_inverseBallGram_le_of_flags hflags habs i j).trans
    (inverseBall_error_le (hdiag (min i j)) (hdiag (max i j)))

end NavierStokes.Nonuniqueness.Exact.November
