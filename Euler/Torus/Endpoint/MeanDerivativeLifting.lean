/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/MeanDerivativeLifting.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.SpatialDerivativeHierarchy

/-!
# The lifting estimate: all derivatives of a solution for the price of one inverse

Derivatives `V` of a solution of a linear equation are bounded by those of the source `F` and the
coefficient `B`, and the bound `A` of the inverse enters once. `TorusEuler.meanDerivativeLifting`:
if `V(s) ≤ A (F(s) + ∑ B(p₁) V(p₂))` over the Leibniz splittings of `s`, `ℓ^|s| F(s) ≤ M` and
`A ℓ^|s| B(s) ≤ C` for words `s` of length at most `N`, then `ℓ^|s| V(s) ≤ A M (1 + 2^N C)^|s|`. The
bound on `B` is for nonempty words only. `Euler.Torus.Endpoint.PhysicalJetEstimates`,
`Euler.Torus.Paper.AppendixDLifting` and `Euler.Torus.Terminal.MeanSpatialInverse` apply the lemma.

## Motivation

Lemma D.3 of the paper (Appendix D) turns an estimate of order zero for a linear equation,
`‖v‖ ≤ A ‖f‖`, into the same estimate for the weighted norms of every order,
`‖v‖_[n] ≤ Cₙ A ‖f‖_[n]`, in which the constant `A` of order zero occurs only once. Its
hypothesis (D.7) says that the weighted derivatives of the coefficients are small against `A`.
Why does the bound of the inverse enter only once, however many derivatives are taken?
Proposition 5.2 applies the lemma to the mean equation, with the constant of Theorem 4.2 as
`A`; this is why the bounds for the mean corrections contain one fixed power of the parent
bound at every order. This module contains the arithmetic of the lemma.

## The idea

Differentiate the equation along a word `s` of directions. The derivative of the solution
solves the same equation, and its source is the derivative of the source minus the Leibniz
terms in which at least one derivative falls on a coefficient. The estimate of order zero gives
`V(s) ≤ A (F(s) + ∑ B(p₁) V(p₂))`, where the sum runs over the splittings of `s` into a
nonempty word `p₁` for the coefficient and a shorter word `p₂` for the solution, `V`, `F`, `B`
are the sizes of the derivatives of the solution, the source and the coefficients, and `A` is
the bound of the inverse. Multiply by the weight `ℓ^|s| = ℓ^|p₁| ℓ^|p₂|`. Each term becomes
`(A ℓ^|p₁| B(p₁)) (ℓ^|p₂| V(p₂))`: the first factor is at most `C` by hypothesis, and the second
is a weighted size of lower order. There are fewer than `2^|s|` splittings. An induction on the
length of `s` gives `ℓ^|s| V(s) ≤ A M (1 + 2^N C)^|s|`, where `M` bounds the weighted source.

## Main results

* **lemma** `TorusEuler.meanDerivativeLifting`: let `V`, `F`, `B` be real functions on words,
  `V ≥ 0`, and let `ℓ, A, M, C ≥ 0`. If for all words `s` of length at most `N` one has
  `ℓ^|s| F(s) ≤ M`, `A ℓ^|s| B(s) ≤ C` when `s` is not empty, and
  `V(s) ≤ A (F(s) + ∑ B(p₁) V(p₂))` over the Leibniz splittings of `s`, then
  `ℓ^|s| V(s) ≤ A M (1 + 2^N C)^|s|` for all these words.

## Relations

The splittings are `TorusEuler.endpointMixedCorrectionPairs`, with their count
`TorusEuler.endpointMixedCorrectionPairs_length_add_one`. The lemma is used by
`TorusEuler.endpointWeightedPhysicalMeanEstimate` for the mean correction, by
`TorusEuler.paperLemmaD3_lifting`, the statement of Lemma D.3 for seminorms (with `ℓ = 1`,
the weights being part of the derivative maps), and by
`TorusEuler.terminalMeanSpatialInverse_wordBounds` in the proof of the auxiliary theorem.

## What stays open

The lemma is about real numbers. The recurrence, that is the differentiated equation together
with the estimate of order zero, and the two weighted bounds are hypotheses; the modules named
above supply them. The constant `(1 + 2^N C)^|s|` is explicit and is not optimized. It grows
with the largest order `N`, where the paper has a constant `Cₙ` for each order.
-/

@[expose] public section

namespace TorusEuler

private theorem sum_list_map_const {I : Type*} (l : List I) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]

/-- In the differentiated mean solve, the coefficient derivatives carry the
scaled factor that pays for the inverse. The estimate retains one factor of
the zeroth-order inverse norm on the forcing. The word list is the actual
ordered Leibniz list with its multiplicities.

Let `V`, `F`, `B` be real functions on the words over a set of directions, with `V ≥ 0`, and let
`ℓ`, `A`, `M`, `C` be nonnegative numbers. Assume for every word `s` of length at most `N`: the
weighted source bound `ℓ ^ s.length * F s ≤ M`; if `s` is not empty, the coefficient bound
`A * (ℓ ^ s.length * B s) ≤ C`, which is condition (D.7) of the paper; and the recurrence
`V s ≤ A * (F s + ∑ B p.1 * V p.2)`, where the sum runs over the Leibniz splittings
`endpointMixedCorrectionPairs s`. Then `ℓ ^ s.length * V s ≤ A * M * (1 + 2 ^ N * C) ^ s.length`
for every word of length at most `N`. Here `A` stands for the bound of the inverse at order
zero, and it occurs once in the conclusion. This is the arithmetic of Lemma D.3 of the paper;
`endpointWeightedPhysicalMeanEstimate` and `paperLemmaD3_lifting` apply it. The proof multiplies
the recurrence by the weight, splits the weight between the coefficient and the solution of
lower order, and argues by strong induction on the length, using that a word of length `n` has
fewer than `2 ^ n` splittings. -/
theorem meanDerivativeLifting {I : Type*} (N : ℕ) (V F B : List I → ℝ)
    {ℓ A M C : ℝ} (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hV : ∀ s : List I, 0 ≤ V s)
    (hf : ∀ s : List I, s.length ≤ N → ℓ ^ s.length * F s ≤ M)
    (hb : ∀ s : List I, 1 ≤ s.length → s.length ≤ N → A * (ℓ ^ s.length * B s) ≤ C)
    (hRec : ∀ s : List I, s.length ≤ N → V s ≤ A * (F s +
      ((endpointMixedCorrectionPairs s).map fun p => B p.1 * V p.2).sum)) :
    ∀ s : List I, s.length ≤ N →
      ℓ ^ s.length * V s ≤ A * M * (1 + (2 : ℝ) ^ N * C) ^ s.length := by
  let G := 1 + (2 : ℝ) ^ N * C
  let L := A * M
  let W (s : List I) := ℓ ^ s.length * V s
  have hG : 1 ≤ G := le_add_of_nonneg_right (by positivity)
  have hL : 0 ≤ L := mul_nonneg hA hM
  have hW (s : List I) : 0 ≤ W s := mul_nonneg (pow_nonneg hℓ _) (hV s)
  -- the weighted recurrence: the weight of `s` is split between the coefficient word and the
  -- solution word of each Leibniz term
  have hStep (s : List I) (hs : s.length ≤ N) :
      W s ≤ L + ((endpointMixedCorrectionPairs s).map
        fun p => (A * (ℓ ^ p.1.length * B p.1)) * W p.2).sum := by
    have hsum :
        (A * ℓ ^ s.length) * ((endpointMixedCorrectionPairs s).map fun p => B p.1 * V p.2).sum =
          ((endpointMixedCorrectionPairs s).map
            fun p => (A * (ℓ ^ p.1.length * B p.1)) * W p.2).sum := by
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [← (endpointMixedCorrectionPairs_mem hp).2.1, pow_add]
      dsimp only [W]
      ring
    calc
      W s ≤ ℓ ^ s.length *
          (A * (F s + ((endpointMixedCorrectionPairs s).map fun p => B p.1 * V p.2).sum)) :=
        mul_le_mul_of_nonneg_left (hRec s hs) (pow_nonneg hℓ _)
      _ = A * (ℓ ^ s.length * F s) +
          (A * ℓ ^ s.length) * ((endpointMixedCorrectionPairs s).map fun p => B p.1 * V p.2).sum := by
        ring
      _ ≤ _ := by rw [hsum]; exact add_le_add (mul_le_mul_of_nonneg_left (hf s hs) hA) le_rfl
  -- strong induction on the length of the word
  have hAll (n : ℕ) : ∀ s : List I, s.length = n → n ≤ N → W s ≤ L * G ^ n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs hN
      have hStep' := hStep s (hs ▸ hN)
      cases n with
      | zero =>
        have hs' := List.length_eq_zero_iff.mp hs
        subst s
        simpa only [endpointMixedCorrectionPairs, List.map_nil, List.sum_nil, add_zero, pow_zero,
          mul_one] using hStep'
      | succ n =>
        -- each Leibniz term is at most `C` times the bound of the lower order
        have hEach :
            ∀ p ∈ endpointMixedCorrectionPairs s,
              (A * (ℓ ^ p.1.length * B p.1)) * W p.2 ≤ C * (L * G ^ n) := by
          intro p hp
          obtain ⟨hpos, hlength, hlt⟩ := endpointMixedCorrectionPairs_mem hp
          have htop : p.1.length ≤ N := by omega
          have hbelow : p.2.length ≤ n := by omega
          have ih' := ih p.2.length (hs ▸ hlt) p.2 rfl (by omega)
          have hv := ih'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hbelow) hL)
          exact mul_le_mul (hb p.1 hpos htop) hv (hW _) hC
        have hsum := List.sum_le_sum
          (f := fun p : List I × List I => (A * (ℓ ^ p.1.length * B p.1)) * W p.2)
          (g := fun _ : List I × List I => C * (L * G ^ n)) hEach
        -- there are fewer than `2 ^ N` terms
        have hcard : ((endpointMixedCorrectionPairs s).length : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast ((Nat.le_add_right _ 1).trans
            ((endpointMixedCorrectionPairs_length_add_one s).le.trans
              (Nat.pow_le_pow_right (by decide) (hs ▸ hN))))
        rw [sum_list_map_const] at hsum
        calc
          W s ≤ L + ((endpointMixedCorrectionPairs s).map
              fun p => (A * (ℓ ^ p.1.length * B p.1)) * W p.2).sum := hStep'
          _ ≤ L + (2 : ℝ) ^ N * (C * (L * G ^ n)) :=
            add_le_add_right (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) _
          _ ≤ (L * G ^ n) + (2 : ℝ) ^ N * (C * (L * G ^ n)) :=
            add_le_add (le_mul_of_one_le_right hL (one_le_pow₀ hG)) le_rfl
          _ = L * G ^ (n + 1) := by rw [pow_succ]; dsimp only [G]; ring
  exact fun s hs => hAll s.length s rfl hs

end TorusEuler
