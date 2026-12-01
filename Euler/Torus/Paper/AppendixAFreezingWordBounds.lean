/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixAFreezingWordBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.SpatialDerivativeHierarchy

/-!
# Lemma A.2: the induction on the order of differentiation, as an inequality for numbers

## Motivation

In the proof of the last assertion of Lemma A.2 of the paper (Appendix A) one differentiates
the equation `ℛ(Bv) = f` and argues by induction on the order: a derivative of `v` is bounded
by the same derivative of `f` and by products of derivatives of `B` with derivatives of `v` of
lower order. How large is the constant that this induction produces? This module answers the
question for the norms alone, as a statement about three families of real numbers. It is the
step that makes the inverse of Lemma A.2 bounded on the spaces `C^{k,1/2}`, which Theorem A.1
uses for the smoothness of the solution of the endpoint problem. Neither main theorem uses
this module.

## The idea

A derivative of order `N` is indexed by a word of `N` coordinates. By the Leibniz rule the
derivative of `Bv` along a word is a sum over the ways to split the letters between `B` and
`v`; there are `2^N` of them, and all but one put at least one derivative on `B`. Suppose the
norms of the derivatives of `B` are at most `b`, those of `f` at most `F`, the inverse of
order zero has norm `a`, and the projection has norm `p`. Then the norm of each derivative of
`v` is at most `a` times the sum of `F` and of `p` times at most `2^N` terms `2 b x`, where
`x` is the norm of a derivative of `v` of lower order. With `K = max(1, a (1 + p 2^N 2b))`, a
strong induction on the length of the word gives the bound `K^(length + 1) F`, hence
`K^(N + 1) F` for every word of length at most `N`. The bound is linear in `F`.

## Main results

* **lemma** `TorusEuler.paperA2_wordNorm_le`: for real numbers `a, p, b, F ≥ 0` and three
  families `coef`, `force`, `solution` of real numbers indexed by words, if for every word of
  length at most `N` one has `0 ≤ coef ≤ b`, `force ≤ F`, and `solution` is at most
  `a (force + p Σ 2 coef(u) solution(t))`, the sum over the splittings `(u, t)` of the word
  with `u` not empty, then `solution ≤ max(1, a (1 + p 2^N 2b))^(N + 1) F` for every such
  word.

## Relations

The splittings of a word are `TorusEuler.endpointMixedCorrectionPairs`, and their number is
counted by `TorusEuler.endpointMixedCorrectionPairs_length_add_one`
(`Euler.Torus.Endpoint.SpatialDerivativeHierarchy`). The hypothesis of the lemma is the
conclusion of `TorusEuler.norm_endpointSpatialMixedDerivative_le_of_equation` of the same
module. `Euler.Torus.Paper.AppendixAFreezingBounded` applies the lemma to the norms of the
coordinate derivatives of the coefficient, of the right side and of the solution, and obtains
`TorusEuler.paperLemmaA2_spatial_holder_boundedInverse` and
`TorusEuler.paperLemmaA2_mixed_holder_boundedInverse`.

## What stays open

The lemma is about real numbers and proves no regularity: that the derivatives exist and
satisfy the recurrence is proved elsewhere. The constant grows with `N` like a power
`N + 1` of a quantity that contains `2^N`; no better dependence on the order is claimed, and
the paper needs none.
-/

@[expose] public section

namespace TorusEuler

/-- Uniform coefficient and forcing word bounds propagate through the exact
Leibniz recurrence of the compressed inverse. The result is linear in the
forcing bound, with a constant depending on the cutoff, inverse, projection,
and coefficient bounds.

Let `a, p, b, F ≥ 0` and let `coef`, `force`, `solution` be real functions of words. Suppose
that for every word of length at most `N`: `0 ≤ coef word ≤ b`; `force word ≤ F`; and
`solution word ≤ a (force word + p Σ 2 coef(u) solution(t))`, where the sum is over the pairs
`(u, t)` of `endpointMixedCorrectionPairs word`, the splittings of the word with at least one
letter in `u`. Then `solution word ≤ max(1, a (1 + p 2^N 2b))^(N + 1) F` for every word of
length at most `N`.

In the application `coef`, `force` and `solution` are the norms of the coordinate derivatives
of the coefficient `B`, of the right side and of the solution of `ℛ(Bv) = f`, `a` is the norm
of the inverse of order zero and `p` the norm of the projection. The proof is a strong
induction on the length of the word: every `t` in the sum is shorter than the word, and the
sum has fewer than `2^N` terms. -/
theorem paperA2_wordNorm_le {I : Type*} (N : ℕ) (a p b F : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (coef force solution : List I → ℝ)
    (hCoef : ∀ word, word.length ≤ N → 0 ≤ coef word ∧ coef word ≤ b)
    (hForce : ∀ word, word.length ≤ N → force word ≤ F)
    (hRec : ∀ word, word.length ≤ N → solution word ≤
      a * (force word + p * ((endpointMixedCorrectionPairs word).map
        fun pair => 2 * coef pair.1 * solution pair.2).sum)) :
    ∀ word, word.length ≤ N →
      solution word ≤ (max 1 (a * (1 + p * ((2 : ℝ) ^ N * (2 * b))))) ^ (N + 1) * F := by
  -- the factor gained by one step of the induction
  let K := max 1 (a * (1 + p * ((2 : ℝ) ^ N * (2 * b))))
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  -- strong induction on the length: a word of length `n` is bounded by `K^(n + 1) F`
  have hWord (word : List I) (hLen : word.length ≤ N) :
      solution word ≤ K ^ (word.length + 1) * F := by
    induction hlen : word.length using Nat.strong_induction_on generalizing word with
    | ind n ih =>
      -- each term of the sum, by the induction hypothesis for the shorter word
      have hLower (pair : List I × List I) (hPair : pair ∈ endpointMixedCorrectionPairs word) :
          2 * coef pair.1 * solution pair.2 ≤ 2 * b * (K ^ n * F) := by
        obtain ⟨_, hEq, hLess⟩ := endpointMixedCorrectionPairs_mem hPair
        have hcb := hCoef pair.1 (by omega)
        have hs := ih pair.2.length (by omega) pair.2 (by omega) rfl
        have hpow := pow_le_pow_right₀ hK (show pair.2.length + 1 ≤ n by omega)
        exact (mul_le_mul_of_nonneg_left
          (hs.trans (mul_le_mul_of_nonneg_right hpow hF)) (mul_nonneg (by norm_num) hcb.1)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb.2 (by norm_num))
            (by positivity))
      -- the sum has at most `2^N` terms
      have hCount : ((endpointMixedCorrectionPairs word).length : ℝ) ≤ (2 : ℝ) ^ N := by
        have hcount := endpointMixedCorrectionPairs_length_add_one word
        have hPow : 2 ^ word.length ≤ (2 : ℕ) ^ N := Nat.pow_le_pow_right (by norm_num) hLen
        exact_mod_cast (show (endpointMixedCorrectionPairs word).length ≤ (2 : ℕ) ^ N by omega)
      have hSum : ((endpointMixedCorrectionPairs word).map
          fun pair => 2 * coef pair.1 * solution pair.2).sum ≤ (2 : ℝ) ^ N * (2 * b * (K ^ n * F)) := by
        refine (List.sum_le_sum hLower).trans ?_
        simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using
          mul_le_mul_of_nonneg_right hCount (show 0 ≤ 2 * b * (K ^ n * F) by positivity)
      have hBase : F ≤ K ^ n * F := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hK) hF
      -- insert the two bounds in the recurrence
      calc
        solution word ≤ a * (force word + p * ((endpointMixedCorrectionPairs word).map
          fun pair => 2 * coef pair.1 * solution pair.2).sum) := hRec word hLen
        _ ≤ a * (K ^ n * F + p * ((2 : ℝ) ^ N * (2 * b * (K ^ n * F)))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add ((hForce word hLen).trans hBase) (mul_le_mul_of_nonneg_left hSum hp)) ha
        _ = (a * (1 + p * ((2 : ℝ) ^ N * (2 * b)))) * (K ^ n * F) := by ring
        _ ≤ K * (K ^ n * F) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = K ^ (n + 1) * F := by rw [pow_succ']; ring
  intro word hLen
  exact (hWord word hLen).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (Nat.succ_le_succ hLen)) hF)

end TorusEuler
