/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodRule
public import NavierStokes.Nonuniqueness.Profile.ResidualBetaCoefficients
public import CAS.Numerics.SinWeightBounds
public import CAS.Numerics.PairPolynomial
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Enclosures of the weights of the period rule from a table of the nodes

## Motivation

The rule on the `2N` points `j π / N` for `∫_0^{π/2}` has weights of both signs, and the
residual certificate needs each of them from both sides. Which natural-number program, on the
stored words of the cosines and sines of the nodes, encloses a weight, and how wide is the
enclosure?

## The idea

The weight of the node `i` is `π/(4N) + (1/N) ∑_{1 ≤ k ≤ N} h_k (μ_k cos (k x_i) + ν_k sin (k x_i))`
with `x_i = i π / N`, and for `k ≥ 1` the moments are `μ_k = ±1/k` or `0` and `ν_k = 1/k`, `2/k`
or `0` (`quarterMoments_eq`). With the stored words `cw`, `sw` (offset `2^63`, scale `2^62`) the
numerator of the term `k` is a difference `P_k - Q_k` of natural numbers (`periodPos`,
`periodNeg`). The quotients by `k` are rounded up in one sum and down in the other
(`periodSumUp`, `periodSumDown`), so two pairs of sums enclose the rational part. The words are
within `2^-62` of the cosines and sines, which costs `(1/N) 2^-62 ∑ h_k (|μ_k| + |ν_k|)`
(`abs_periodRuleWeight_sub_le`), at most `periodErr` units. The term `π/(4N)` is enclosed by
the 20 decimals of `Real.pi_gt_d20` and `Real.pi_lt_d20`.

## Main results

All for every mesh `NB > 0` of the table (the rule has `N = 2 NB`), every number `g` of guard
bits and every node `i` (scope: all).

* `periodPos`, `periodNeg`, `periodPos_sub_periodNeg`: the numerators of a term.
* `periodSumUp`, `periodSumDown`, `periodSumDown_le`, `le_periodSumUp`: the rounded sums.
* `periodWeightUpper`, `periodWeightLower`: the two ends of the enclosure, as pairs over
  `N 2^(63 + g)`.
* `quarterPeriodWeight_mem_enclosure`: the weight lies between them, after the term of `π`.

## Relations

`PDE.Analysis.quarterPeriodWeight`, `abs_periodRuleWeight_sub_le` and `quarterMoments_eq` are
those of the staged `PeriodRule.lean`. The words are `NavierStokes.SpectralProfile.betaWord`
with `abs_betaModesOf_sub_le`. `CAS.Numerics.sinWeightUpper` is the one-sided analogue for the
sine weights; `le_natCast_ceilDiv` and `trapezoidDouble_eq` are used from it.
`EigenResidual.Chain` uses the enclosure.

## What stays open

The enclosure is about `(2 + 4 H_N) · 2^-62 / N` wide, with `H_N = 1 + 1/2 + … + 1/N`
(`2.03 · 10⁻²¹` for `N = 4016`). Nothing here uses the symmetry of the weights under
`i ↦ N - i`, which would halve the work of the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.SpectralProfile

/-! ### The numerators of a term -/

/-- The positive part of the numerator of the term `k ≥ 1`, from the words `cw k`, `sw k` of
`cos (k x)` and `sin (k x)`: the moments are `(1, 1)/k`, `(0, 2)/k`, `(-1, 1)/k`, `(0, 0)` for
`k ≡ 1, 2, 3, 0` modulo `4`. -/
def periodPos (cw sw : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k % 4 = 1 then cw k + sw k else if k % 4 = 2 then 2 * sw k else if k % 4 = 3 then sw k
  else 0

/-- The negative part of the numerator of the term `k ≥ 1`: the offsets `2^63` of the words,
and the cosine word where its moment is negative. It does not use the sine words. -/
def periodNeg (cw : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k % 4 = 1 then 2 ^ 64 else if k % 4 = 2 then 2 ^ 64 else if k % 4 = 3 then cw k else 0

/-- The difference of the two parts is the numerator of the term: the integer moments times the
words without their offsets. For all words and every `k`. -/
theorem periodPos_sub_periodNeg (cw sw : ℕ → ℕ) (k : ℕ) :
    (periodPos cw sw k : ℝ) - periodNeg cw k =
      (if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0) * ((cw k : ℝ) - 2 ^ 63) +
        (if k % 4 = 0 then 0 else if k % 4 = 2 then 2 else 1) * ((sw k : ℝ) - 2 ^ 63) := by
  unfold periodPos periodNeg
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
    simp [h] <;> ring

/-- The moments of the term `k + 1` at values `c`, `s` that are the words `cw`, `sw` without
their offsets over `2^62`: the two parts over `(k + 1) 2^62`. -/
theorem quarterMoments_mul_words (cw sw : ℕ → ℕ) (k : ℕ) :
    quarterCosineMoment (k + 1) * (((cw (k + 1) : ℝ) - 2 ^ 63) / 2 ^ 62) +
        quarterSineMoment (k + 1) * (((sw (k + 1) : ℝ) - 2 ^ 63) / 2 ^ 62) =
      ((periodPos cw sw (k + 1) : ℝ) - periodNeg cw (k + 1)) / (((k + 1 : ℕ) : ℝ) * 2 ^ 62) := by
  obtain ⟨hc, hs⟩ := quarterMoments_eq (Nat.succ_pos k)
  have hk : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [hc, hs, periodPos_sub_periodNeg]
  field_simp

/-- The moments of the term `k + 1` are at most `2 / (k + 1)` together. -/
theorem abs_quarterMoments_le (k : ℕ) :
    |quarterCosineMoment (k + 1)| + |quarterSineMoment (k + 1)| ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨hc, hs⟩ := quarterMoments_eq (Nat.succ_pos k)
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [hc, hs, abs_div, abs_div, abs_of_pos hk, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hk.le
  rcases (by omega : (k + 1) % 4 = 0 ∨ (k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2 ∨ (k + 1) % 4 = 3)
    with h | h | h | h <;> simp [h] <;> norm_num

/-! ### The rounded sums -/

/-- The sum over `1 ≤ k ≤ N` of `2 h_k f(k) 2^g / k`, each quotient rounded up. -/
def periodSumUp (N g : ℕ) (f : ℕ → ℕ) : ℕ :=
  natSum N fun i ↦ (trapezoidDouble N (i + 1) * f (i + 1) * 2 ^ g + (i + 1) - 1) / (i + 1)

/-- The sum over `1 ≤ k ≤ N` of `2 h_k f(k) 2^g / k`, each quotient rounded down. -/
def periodSumDown (N g : ℕ) (f : ℕ → ℕ) : ℕ :=
  natSum N fun i ↦ trapezoidDouble N (i + 1) * f (i + 1) * 2 ^ g / (i + 1)

/-- The exact sum that the two rounded sums enclose. -/
noncomputable def periodSum (N g : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range N, ((trapezoidDouble N (i + 1) * f (i + 1) * 2 ^ g : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)

/-- The sum rounded down is below the exact sum, for every `N`, `g` and `f`. -/
theorem periodSumDown_le (N g : ℕ) (f : ℕ → ℕ) : (periodSumDown N g f : ℝ) ≤ periodSum N g f := by
  rw [periodSumDown, natSum_eq_sum, Nat.cast_sum]
  exact sum_le_sum fun i _ ↦ Nat.cast_div_le

/-- The exact sum is below the sum rounded up, for every `N`, `g` and `f`. -/
theorem le_periodSumUp (N g : ℕ) (f : ℕ → ℕ) : periodSum N g f ≤ periodSumUp N g f := by
  rw [periodSumUp, natSum_eq_sum, Nat.cast_sum]
  exact sum_le_sum fun i _ ↦ le_natCast_ceilDiv _ _ (Nat.succ_pos i)

/-- The numerator of the bound of the table error over `N 2^(63 + g)`: `2^(g + 1)` for the
term `k = 0` and `2^(g + 2) / k`, rounded up, for `1 ≤ k ≤ N`. -/
def periodErr (N g : ℕ) : ℕ :=
  2 ^ (g + 1) + natSum N fun i ↦ (4 * 2 ^ g + (i + 1) - 1) / (i + 1)

/-- The exact sum `∑_{1 ≤ k ≤ N} 2^(g + 2) / k` is below its rounded form. -/
theorem sum_div_le_periodErr (N g : ℕ) :
    (2 : ℝ) ^ (g + 1) + ∑ i ∈ range N, (4 * 2 ^ g : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ periodErr N g := by
  rw [periodErr, natSum_eq_sum]
  push_cast
  refine add_le_add le_rfl (sum_le_sum fun i _ ↦ ?_)
  have h := le_natCast_ceilDiv (4 * 2 ^ g) (i + 1) (Nat.succ_pos i)
  push_cast at h
  exact h

/-! ### The enclosure -/

variable {NB lit : ℕ}

/-- The upper end of the enclosure of the weight of the node `i`, a pair over `N 2^(63 + g)`
with `N = 2 NB`, before the term of `π`. -/
def periodWeightUpper (NB lit g i : ℕ) : ℕ × ℕ :=
  (periodSumUp (2 * NB) g
      (periodPos (fun k ↦ betaWord NB lit 0 k i) (fun k ↦ betaWord NB lit 1 k i)) +
      periodErr (2 * NB) g,
    periodSumDown (2 * NB) g
      (periodNeg fun k ↦ betaWord NB lit 0 k i))

/-- The lower end of the enclosure of the weight of the node `i`, a pair over `N 2^(63 + g)`
with `N = 2 NB`, before the term of `π`. -/
def periodWeightLower (NB lit g i : ℕ) : ℕ × ℕ :=
  (periodSumDown (2 * NB) g
      (periodPos (fun k ↦ betaWord NB lit 0 k i) (fun k ↦ betaWord NB lit 1 k i)),
    periodSumUp (2 * NB) g
        (periodNeg fun k ↦ betaWord NB lit 0 k i) +
      periodErr (2 * NB) g)

/-- **The weight against the sum with the stored modes.** For a table of mesh `NB > 0` that
holds `trigTable NB 62`, the weight of the node `i` of the rule with `N = 2 NB` is within the
table error of `π/(4N)` plus the sum over `1 ≤ k ≤ N` with the stored modes. -/
theorem abs_quarterPeriodWeight_sub_le (hNB : 0 < NB)
    {words : Binary64WordTree (2 * (4 * NB + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * NB + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable NB 62 k) (i : ℕ) :
    |quarterPeriodWeight (2 * NB) i - (Real.pi / (4 * ((2 * NB : ℕ) : ℝ)) +
        1 / ((2 * NB : ℕ) : ℝ) * ∑ k ∈ range (2 * NB), trapezoidFactor (2 * NB) (k + 1) *
          (quarterCosineMoment (k + 1) * betaModesOf NB lit i 0 (k + 1) +
            quarterSineMoment (k + 1) * betaModesOf NB lit i 1 (k + 1)))| ≤
      1 / ((2 * NB : ℕ) : ℝ) * ∑ k ∈ range (2 * NB + 1), trapezoidFactor (2 * NB) k *
        ((|quarterCosineMoment k| + |quarterSineMoment k|) * (1 / 2 ^ 62)) := by
  have hmode := abs_betaModesOf_sub_le hNB hlit hwords i
  have hx : ∀ k : ℕ, (k : ℝ) * ((i : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ)) =
      k * (i * Real.pi / (2 * (NB : ℝ))) := fun k ↦ by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hc : ∀ k ≤ 2 * NB, |Real.cos (k * (i * Real.pi / ((2 * NB : ℕ) : ℝ))) -
      (if k = 0 then 1 else betaModesOf NB lit i 0 k)| ≤ 1 / 2 ^ 62 := by
    intro k _
    split_ifs with h0
    · subst h0
      simp
    · have h := hmode 0 k
      rw [trigMode_zero] at h
      rw [hx k, abs_sub_comm]
      exact h
  have hs : ∀ k ≤ 2 * NB, |Real.sin (k * (i * Real.pi / ((2 * NB : ℕ) : ℝ))) -
      betaModesOf NB lit i 1 k| ≤ 1 / 2 ^ 62 := by
    intro k _
    have h := hmode 1 k
    rw [trigMode_one] at h
    rw [hx k, abs_sub_comm]
    exact h
  have h := abs_periodRuleWeight_sub_le quarterCosineMoment quarterSineMoment i
    (fun k ↦ if k = 0 then 1 else betaModesOf NB lit i 0 k)
    (fun k ↦ betaModesOf NB lit i 1 k) hc hs
  have h0 : trapezoidFactor (2 * NB) 0 * (quarterCosineMoment 0 *
      (if (0 : ℕ) = 0 then (1 : ℝ) else betaModesOf NB lit i 0 0) +
        quarterSineMoment 0 * betaModesOf NB lit i 1 0) = Real.pi / 4 := by
    have hc0 : quarterCosineMoment 0 = Real.pi / 2 := by simp [quarterCosineMoment]
    have hs0 : quarterSineMoment 0 = 0 := by simp [quarterSineMoment]
    rw [trapezoidFactor_zero, hc0, hs0, ite_eq_left rfl]
    ring
  have hk : ∀ k ∈ range (2 * NB), trapezoidFactor (2 * NB) (k + 1) *
      (quarterCosineMoment (k + 1) *
        (if k + 1 = 0 then (1 : ℝ) else betaModesOf NB lit i 0 (k + 1)) +
          quarterSineMoment (k + 1) * betaModesOf NB lit i 1 (k + 1)) =
      trapezoidFactor (2 * NB) (k + 1) * (quarterCosineMoment (k + 1) *
        betaModesOf NB lit i 0 (k + 1) +
          quarterSineMoment (k + 1) * betaModesOf NB lit i 1 (k + 1)) := fun k _ ↦ by
    rw [ite_eq_right (Nat.succ_ne_zero k)]
  rw [sum_range_succ', sum_congr rfl hk, h0] at h
  rw [quarterPeriodWeight]
  convert h using 2
  ring

/-- The bound of the table error in units of `1 / (N 2^(63 + g))`, for every `N > 0`. -/
theorem tableError_le_periodErr {N : ℕ} (hN : 0 < N) (g : ℕ) :
    1 / (N : ℝ) * ∑ k ∈ range (N + 1), trapezoidFactor N k *
        ((|quarterCosineMoment k| + |quarterSineMoment k|) * (1 / 2 ^ 62)) ≤
      (periodErr N g : ℝ) / (N * 2 ^ (63 + g)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : trapezoidFactor N 0 * ((|quarterCosineMoment 0| + |quarterSineMoment 0|) *
      (1 / 2 ^ 62)) ≤ 1 / 2 ^ 62 := by
    have hc0 : quarterCosineMoment 0 = Real.pi / 2 := by simp [quarterCosineMoment]
    have hs0 : quarterSineMoment 0 = 0 := by simp [quarterSineMoment]
    rw [trapezoidFactor_zero, hc0, hs0, abs_zero, add_zero, abs_of_pos (by positivity)]
    calc 1 / 2 * (Real.pi / 2 * (1 / 2 ^ 62)) = Real.pi / 4 * (1 / 2 ^ 62) := by ring
      _ ≤ 1 * (1 / 2 ^ 62) := by
          gcongr
          linarith [Real.pi_le_four]
      _ = 1 / 2 ^ 62 := one_mul _
  have hk : ∀ k ∈ range N, trapezoidFactor N (k + 1) *
      ((|quarterCosineMoment (k + 1)| + |quarterSineMoment (k + 1)|) * (1 / 2 ^ 62)) ≤
      2 / ((k + 1 : ℕ) : ℝ) * (1 / 2 ^ 62) := fun k _ ↦ by
    have h1 := abs_quarterMoments_le k
    have h2 := (trapezoidFactor_pos N (k + 1)).le
    have h3 : (0 : ℝ) ≤ 2 / ((k + 1 : ℕ) : ℝ) := by positivity
    calc trapezoidFactor N (k + 1) *
          ((|quarterCosineMoment (k + 1)| + |quarterSineMoment (k + 1)|) * (1 / 2 ^ 62))
        ≤ 1 * (2 / ((k + 1 : ℕ) : ℝ) * (1 / 2 ^ 62)) :=
          mul_le_mul (trapezoidFactor_le_one N (k + 1))
            (mul_le_mul_of_nonneg_right h1 (by positivity))
            (by positivity) zero_le_one
      _ = 2 / ((k + 1 : ℕ) : ℝ) * (1 / 2 ^ 62) := one_mul _
  have hsum := add_le_add (sum_le_sum hk) h0
  rw [← sum_range_succ' (fun k ↦ trapezoidFactor N k *
    ((|quarterCosineMoment k| + |quarterSineMoment k|) * (1 / 2 ^ 62)))] at hsum
  have herr := sum_div_le_periodErr N g
  rw [le_div_iff₀ (by positivity)]
  calc (1 / (N : ℝ) * ∑ k ∈ range (N + 1), trapezoidFactor N k *
        ((|quarterCosineMoment k| + |quarterSineMoment k|) * (1 / 2 ^ 62))) * (N * 2 ^ (63 + g))
      ≤ 1 / (N : ℝ) * (∑ k ∈ range N, 2 / ((k + 1 : ℕ) : ℝ) * (1 / 2 ^ 62) + 1 / 2 ^ 62) *
          (N * 2 ^ (63 + g)) := by
        gcongr
    _ = 2 ^ (g + 1) + ∑ i ∈ range N, (4 * 2 ^ g : ℝ) / ((i + 1 : ℕ) : ℝ) := by
        rw [show (2 : ℝ) ^ (63 + g) = 2 ^ 62 * 2 ^ (g + 1) by rw [← pow_add]; congr 1; omega,
          show (4 : ℝ) * 2 ^ g = 2 * 2 ^ (g + 1) by rw [pow_succ]; ring]
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
        field_simp
        ring
    _ ≤ periodErr N g := herr

/-- **The enclosure of a weight of the period rule.** For a table of mesh `NB > 0` that holds
`trigTable NB 62`, every number `g` of guard bits and every node `i`, the weight
`quarterPeriodWeight (2 NB) i` lies between the two ends over `N 2^(63 + g)`, `N = 2 NB`, each
with the term `π/(4N)` in its 20 decimals. -/
theorem quarterPeriodWeight_mem_enclosure (hNB : 0 < NB)
    {words : Binary64WordTree (2 * (4 * NB + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * NB + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable NB 62 k) (g i : ℕ) :
    (pairValue (periodWeightLower NB lit g i) : ℝ) / (((2 * NB : ℕ) : ℝ) * 2 ^ (63 + g)) +
          3.14159265358979323846 / (4 * ((2 * NB : ℕ) : ℝ)) ≤ quarterPeriodWeight (2 * NB) i ∧
      quarterPeriodWeight (2 * NB) i ≤
        (pairValue (periodWeightUpper NB lit g i) : ℝ) / (((2 * NB : ℕ) : ℝ) * 2 ^ (63 + g)) +
          3.14159265358979323847 / (4 * ((2 * NB : ℕ) : ℝ)) := by
  set N : ℕ := 2 * NB with hNdef
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set cw : ℕ → ℕ := fun k ↦ betaWord NB lit 0 k i with hcw
  set sw : ℕ → ℕ := fun k ↦ betaWord NB lit 1 k i with hsw
  have hD : (0 : ℝ) < (N : ℝ) * 2 ^ (63 + g) := by positivity
  -- the sum with the stored modes, in the two exact sums
  have hterm : ∀ k ∈ range N, trapezoidFactor N (k + 1) *
      (quarterCosineMoment (k + 1) * betaModesOf NB lit i 0 (k + 1) +
        quarterSineMoment (k + 1) * betaModesOf NB lit i 1 (k + 1)) =
      (((trapezoidDouble N (k + 1) * periodPos cw sw (k + 1) * 2 ^ g : ℕ) : ℝ) /
          ((k + 1 : ℕ) : ℝ) -
        ((trapezoidDouble N (k + 1) * periodNeg cw (k + 1) * 2 ^ g : ℕ) : ℝ) /
          ((k + 1 : ℕ) : ℝ)) / 2 ^ (63 + g) := fun k _ ↦ by
    have hk : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hd := trapezoidDouble_eq N (k + 1)
    have hm := quarterMoments_mul_words cw sw k
    simp only [betaModesOf, hcw, hsw, Fin.val_zero, Fin.val_one] at hm ⊢
    rw [hm]
    push_cast
    rw [hd, pow_add]
    field_simp
  have hsumeq : 1 / (N : ℝ) * ∑ k ∈ range N, trapezoidFactor N (k + 1) *
      (quarterCosineMoment (k + 1) * betaModesOf NB lit i 0 (k + 1) +
        quarterSineMoment (k + 1) * betaModesOf NB lit i 1 (k + 1)) =
      (periodSum N g (periodPos cw sw) - periodSum N g (periodNeg cw)) /
        ((N : ℝ) * 2 ^ (63 + g)) := by
    rw [sum_congr rfl hterm, ← sum_div, sum_sub_distrib, periodSum, periodSum]
    field_simp
  have hw := abs_le.mp (abs_quarterPeriodWeight_sub_le hNB hlit hwords i)
  rw [← hNdef, hsumeq] at hw
  have herr := tableError_le_periodErr hN g
  have hpU := le_periodSumUp N g (periodPos cw sw)
  have hpD := periodSumDown_le N g (periodPos cw sw)
  have hqU := le_periodSumUp N g (periodNeg cw)
  have hqD := periodSumDown_le N g (periodNeg cw)
  have hπ1 := Real.pi_gt_d20
  have hπ2 := Real.pi_lt_d20
  have hπlo : 3.14159265358979323846 / (4 * (N : ℝ)) ≤ Real.pi / (4 * (N : ℝ)) :=
    div_le_div_of_nonneg_right hπ1.le (by positivity)
  have hπhi : Real.pi / (4 * (N : ℝ)) ≤ 3.14159265358979323847 / (4 * (N : ℝ)) :=
    div_le_div_of_nonneg_right hπ2.le (by positivity)
  have hlow : (pairValue (periodWeightLower NB lit g i) : ℝ) / ((N : ℝ) * 2 ^ (63 + g)) ≤
      (periodSum N g (periodPos cw sw) - periodSum N g (periodNeg cw)) /
          ((N : ℝ) * 2 ^ (63 + g)) - (periodErr N g : ℝ) / (N * 2 ^ (63 + g)) := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    simp only [periodWeightLower, pairValue, ← hNdef]
    push_cast
    linarith
  have hupp : (periodSum N g (periodPos cw sw) - periodSum N g (periodNeg cw)) /
        ((N : ℝ) * 2 ^ (63 + g)) + (periodErr N g : ℝ) / (N * 2 ^ (63 + g)) ≤
      (pairValue (periodWeightUpper NB lit g i) : ℝ) / ((N : ℝ) * 2 ^ (63 + g)) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    simp only [periodWeightUpper, pairValue, ← hNdef]
    push_cast
    linarith
  constructor <;> linarith [hw.1, hw.2]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
