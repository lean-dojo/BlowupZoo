/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# The Cotlar-Stein lemma

`cotlarStein`: if a finite family of bounded operators `T i` on a complex Hilbert space has
`|T i* T j| ≤ γ i j^2` and `|T i T j*| ≤ γ i j^2` for nonnegative `γ` and `S`, with row sums of
`γ` at most `S`, then `|Σ T i| ≤ S`. It follows from the same statement in any C*-algebra,
`cstar_cotlarStein`, which symmetrises `γ` to get the column bound from the row bound. The proof is
the classical one: expand `(T T*)^m` for `T = Σ T i` into words of `2m` factors, bound each word by
a chain of `γ`s through two groupings (`norm_word_le`), sum the chains (`sum_chain_le`), and let `m`
grow so that the number of terms disappears under the `2m`-th root (`le_of_pow_two_pow_le`).
`truncated_L2_dyadic` applies it to the dyadic shells of a truncated homogeneous kernel.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series 43, Princeton University Press, 1993,
  [doi:10.1515/9781400883929](https://doi.org/10.1515/9781400883929). Chapter VII,
  Pseudo-Differential and Singular Integral Operators: Almost Orthogonality.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

section CStar

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
variable {α : Type*}

/-- The product `T p.1 * star (T p.2)` attached to a pair of indices. -/
def pairOp (T : α → A) (p : α × α) : A := T p.1 * star (T p.2)

/-- The tail `star (T j) * T q₁ * star (T q₂) * ...` of a word of pair products, regrouped from the
second factor on. -/
def tailOp (T : α → A) : α → List (α × α) → A
  | j, [] => star (T j)
  | j, q :: w => (star (T j) * T q.1) * tailOp T q.2 w

/-- The bound `N γ^2 ⋯` on the tail of a word, from the regrouped products `star (T j) * T q₁`. -/
def tailBd (N : ℝ) (γ : α → α → ℝ) : α → List (α × α) → ℝ
  | _, [] => N
  | j, q :: w => γ j q.1 ^ 2 * tailBd N γ q.2 w

/-- The chain `γ p₁ p₂ γ p₂ q₁ γ q₁ q₂ ⋯` of a word of index pairs, the geometric mean of the two
groupings. -/
def chain (γ : α → α → ℝ) : List (α × α) → ℝ
  | [] => 1
  | [p] => γ p.1 p.2
  | p :: q :: w => γ p.1 p.2 * γ p.2 q.1 * chain γ (q :: w)

/-- The unit of a C*-ring has norm at most one. -/
private theorem cstar_norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  have h := CStarRing.norm_self_mul_star (x := (1 : A))
  rw [star_one, mul_one] at h
  nlinarith [norm_nonneg (1 : A)]

/-- `|x| ≤ c` when `|x* x| ≤ c^2` and `c ≥ 0`. -/
private theorem norm_le_of_norm_star_mul_self_le (x : A) (c : ℝ) (hc : 0 ≤ c)
    (h : ‖star x * x‖ ≤ c ^ 2) : ‖x‖ ≤ c := by
  have h' : ‖x‖ * ‖x‖ ≤ c ^ 2 := by rwa [CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg x]

/-- `|x|^(2^(k+1)) = |(x x*)^(2^k)|` in a C*-ring. -/
private theorem cstar_norm_pow_two_pow_succ (x : A) (k : ℕ) :
    ‖x‖ ^ 2 ^ (k + 1) = ‖(x * star x) ^ 2 ^ k‖ := by
  rw [(IsSelfAdjoint.mul_star_self x).norm_pow_two_pow k, CStarRing.norm_self_mul_star, ← sq,
    ← pow_mul, pow_succ']

/-- A word of pair products is bounded by the product of the `γ^2` of its pairs. -/
private theorem norm_prod_pairOp_le (T : α → A) (γ : α → α → ℝ)
    (h2 : ∀ i j, ‖T i * star (T j)‖ ≤ γ i j ^ 2) (w : List (α × α)) :
    ‖(w.map (pairOp T)).prod‖ ≤ (w.map fun p ↦ γ p.1 p.2 ^ 2).prod := by
  induction w with
  | nil => simpa using cstar_norm_one_le (A := A)
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul (h2 p.1 p.2) ih (norm_nonneg _) (sq_nonneg _))

omit [CStarRing A] in
/-- A word of pair products regrouped as `T p.1` times a tail. -/
private theorem prod_pairOp_cons (T : α → A) (p : α × α) (w : List (α × α)) :
    ((p :: w).map (pairOp T)).prod = T p.1 * tailOp T p.2 w := by
  induction w generalizing p with
  | nil => simp [pairOp, tailOp]
  | cons q w ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [ih q]
    simp only [pairOp, tailOp, mul_assoc]

/-- The tail of a word is bounded by `tailBd`. -/
private theorem norm_tailOp_le (T : α → A) (γ : α → α → ℝ) (N : ℝ) (hN : ∀ i, ‖T i‖ ≤ N)
    (h1 : ∀ i j, ‖star (T i) * T j‖ ≤ γ i j ^ 2) (j : α) (w : List (α × α)) :
    ‖tailOp T j w‖ ≤ tailBd N γ j w := by
  induction w generalizing j with
  | nil => simpa [tailOp, tailBd, norm_star] using hN j
  | cons q w ih =>
    simp only [tailOp, tailBd]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h1 j q.1) (ih q.2) (norm_nonneg _) (sq_nonneg _))

/-- The chain of a word is nonnegative. -/
private theorem chain_nonneg (γ : α → α → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (w : List (α × α)) :
    0 ≤ chain γ w := by
  match w with
  | [] => simp [chain]
  | p :: w =>
    induction w generalizing p with
    | nil => simpa [chain] using hγ p.1 p.2
    | cons q w ih =>
      simp only [chain]
      exact mul_nonneg (mul_nonneg (hγ _ _) (hγ _ _)) (ih q)

/-- The two groupings combine: the product of the pair bounds times the tail bound is `N` times the
square of the chain. -/
private theorem prod_sq_mul_tailBd (N : ℝ) (γ : α → α → ℝ) (p : α × α) (w : List (α × α)) :
    ((p :: w).map fun q ↦ γ q.1 q.2 ^ 2).prod * tailBd N γ p.2 w = N * chain γ (p :: w) ^ 2 := by
  induction w generalizing p with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, tailBd, chain]
    ring
  | cons q w ih =>
    have e := ih q
    simp only [List.map_cons, List.prod_cons, tailBd, chain] at e ⊢
    linear_combination (γ p.1 p.2 ^ 2 * γ p.2 q.1 ^ 2) * e

/-- A word of pair products is bounded by `S` times its chain. -/
private theorem norm_word_le (T : α → A) (γ : α → α → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (S : ℝ)
    (hS : 0 ≤ S) (hT : ∀ i, ‖T i‖ ≤ S) (h1 : ∀ i j, ‖star (T i) * T j‖ ≤ γ i j ^ 2)
    (h2 : ∀ i j, ‖T i * star (T j)‖ ≤ γ i j ^ 2) (p : α × α) (w : List (α × α)) :
    ‖((p :: w).map (pairOp T)).prod‖ ≤ S * chain γ (p :: w) := by
  have hA := norm_prod_pairOp_le T γ h2 (p :: w)
  have hB : ‖((p :: w).map (pairOp T)).prod‖ ≤ S * tailBd S γ p.2 w := by
    rw [prod_pairOp_cons]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hT p.1) (norm_tailOp_le T γ S hT h1 p.2 w) (norm_nonneg _) hS)
  have hsq : ‖((p :: w).map (pairOp T)).prod‖ ^ 2 ≤ (S * chain γ (p :: w)) ^ 2 := by
    have e := prod_sq_mul_tailBd S γ p w
    calc ‖((p :: w).map (pairOp T)).prod‖ ^ 2
        = ‖((p :: w).map (pairOp T)).prod‖ * ‖((p :: w).map (pairOp T)).prod‖ := sq _
      _ ≤ ((p :: w).map fun q ↦ γ q.1 q.2 ^ 2).prod * (S * tailBd S γ p.2 w) :=
          mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)
      _ = (S * chain γ (p :: w)) ^ 2 := by linear_combination S * e
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hS (chain_nonneg γ hγ _))
    two_ne_zero).1 hsq

/-- A sum over words of length `m + 1` splits by the first letter. -/
private theorem sum_ofFn_succ {β M : Type*} [Fintype β] [AddCommMonoid M] (m : ℕ) (g : List β → M) :
    ∑ w : Fin (m + 1) → β, g (List.ofFn w) = ∑ b : β, ∑ w : Fin m → β, g (b :: List.ofFn w) := by
  rw [← Fintype.sum_prod_type' (fun b (w : Fin m → β) ↦ g (b :: List.ofFn w))]
  exact Fintype.sum_equiv (Fin.consEquiv fun _ ↦ β).symm _ _ (fun w ↦ by
    simp only [List.ofFn_succ, Fin.consEquiv_symm_apply]; rfl)

/-- The power of a sum as a sum over words: `(Σ_b L b)^m = Σ_w Π L (w i)`, in any semiring. -/
private theorem pow_sum_eq_sum_words {R β : Type*} [Semiring R] [Fintype β] (L : β → R) (m : ℕ) :
    (∑ b : β, L b) ^ m = ∑ w : Fin m → β, ((List.ofFn w).map L).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, sum_ofFn_succ m (fun l ↦ (l.map L).prod)]
    simp only [List.map_cons, List.prod_cons]

omit [CStarRing A] in
/-- `(Σ T i)(Σ T j)* = Σ` of the pair products. -/
private theorem sum_mul_star_sum [Fintype α] (T : α → A) :
    (∑ i : α, T i) * star (∑ j : α, T j) = ∑ p : α × α, pairOp T p := by
  simp only [pairOp]
  rw [star_sum, Finset.sum_mul_sum]
  exact (Fintype.sum_prod_type' (fun i j ↦ T i * star (T j))).symm

/-- A sum of two-step chains `Σ_p γ p₁ p₂ γ p₂ q` is at most `S^2` when column sums are at most `S`.
-/
private theorem sum_pair_gamma_le [Fintype α] (γ : α → α → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (S : ℝ)
    (hS : 0 ≤ S) (hcol : ∀ j, ∑ i : α, γ i j ≤ S) (q : α) :
    ∑ p : α × α, γ p.1 p.2 * γ p.2 q ≤ S ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  calc ∑ j, ∑ i, γ i j * γ j q = ∑ j, (∑ i, γ i j) * γ j q := by simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, S * γ j q :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (hγ j q)
    _ = S * ∑ j, γ j q := (Finset.mul_sum ..).symm
    _ ≤ S * S := mul_le_mul_of_nonneg_left (hcol q) hS
    _ = S ^ 2 := (sq S).symm

/-- The sum of the chains over words of `m + 1` pairs is at most `|α| S^(2m + 1)`. -/
private theorem sum_chain_le [Fintype α] (γ : α → α → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (S : ℝ)
    (hS : 0 ≤ S) (hrow : ∀ i, ∑ j : α, γ i j ≤ S) (hcol : ∀ j, ∑ i : α, γ i j ≤ S) (m : ℕ) :
    ∑ w : Fin (m + 1) → α × α, chain γ (List.ofFn w) ≤ (Fintype.card α : ℝ) * S ^ (2 * m + 1) := by
  induction m with
  | zero =>
    rw [sum_ofFn_succ 0 (chain γ)]
    simp only [List.ofFn_zero, chain, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
      one_smul, mul_zero, zero_add, pow_one]
    calc ∑ b : α × α, γ b.1 b.2 = ∑ i, ∑ j, γ i j := Fintype.sum_prod_type' _
      _ ≤ ∑ _i : α, S := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (Fintype.card α : ℝ) * S := by simp [Finset.sum_const, Finset.card_univ]
  | succ m ih =>
    have step : ∀ p : α × α, ∑ w : Fin (m + 1) → α × α, chain γ (p :: List.ofFn w)
        = ∑ q : α × α, ∑ w : Fin m → α × α,
            γ p.1 p.2 * γ p.2 q.1 * chain γ (q :: List.ofFn w) := by
      intro p
      refine (sum_ofFn_succ m (fun l ↦ chain γ (p :: l))).trans ?_
      simp only [chain]
    rw [sum_ofFn_succ (m + 1) (chain γ)]
    simp only [step]
    calc ∑ p : α × α, ∑ q : α × α, ∑ w : Fin m → α × α,
          γ p.1 p.2 * γ p.2 q.1 * chain γ (q :: List.ofFn w)
        = ∑ q : α × α, ∑ w : Fin m → α × α,
            (∑ p : α × α, γ p.1 p.2 * γ p.2 q.1) * chain γ (q :: List.ofFn w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ q : α × α, ∑ w : Fin m → α × α, S ^ 2 * chain γ (q :: List.ofFn w) :=
          Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_right (sum_pair_gamma_le γ hγ S hS hcol q.1)
              (chain_nonneg γ hγ _)
      _ = S ^ 2 * ∑ w : Fin (m + 1) → α × α, chain γ (List.ofFn w) := by
          rw [sum_ofFn_succ m (chain γ)]
          simp only [Finset.mul_sum]
      _ ≤ S ^ 2 * ((Fintype.card α : ℝ) * S ^ (2 * m + 1)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg S)
      _ = (Fintype.card α : ℝ) * S ^ (2 * (m + 1) + 1) := by ring

/-- If `x^(2^(k+1)) ≤ c S^(2^(k+1))` for every `k`, then `x ≤ S`. -/
private theorem le_of_pow_two_pow_le (x S c : ℝ) (hS : 0 ≤ S)
    (h : ∀ k : ℕ, x ^ 2 ^ (k + 1) ≤ c * S ^ 2 ^ (k + 1)) : x ≤ S := by
  by_contra hlt
  push Not at hlt
  have hx0 : 0 < x := lt_of_le_of_lt hS hlt
  rcases eq_or_lt_of_le hS with hS0 | hS0
  · have h0 := h 0
    rw [← hS0] at h0
    norm_num at h0
    nlinarith [h0, hx0]
  · set r := x / S with hr
    have hr1 : 1 < r := (one_lt_div hS0).2 hlt
    have hr1' : 0 < r - 1 := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (c / (r - 1))
    have hcN : c < N * (r - 1) := (div_lt_iff₀ hr1').1 hN
    have hN2 : (N : ℝ) ≤ 2 ^ (N + 1) := by
      have h2 : N ≤ 2 ^ (N + 1) :=
        N.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))
      exact_mod_cast h2
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) (2 ^ (N + 1))
    rw [add_sub_cancel] at hbern
    push_cast at hbern
    have hpow : r ^ 2 ^ (N + 1) ≤ c := by
      rw [hr, div_pow, div_le_iff₀ (pow_pos hS0 _)]
      exact h N
    have hprod := mul_le_mul_of_nonneg_right hN2 hr1'.le
    linarith

/-- The Cotlar-Stein lemma in a C*-algebra with both the row and the column bounds on `γ`. -/
private theorem cstar_cotlarStein_aux [Fintype α] (T : α → A) (γ : α → α → ℝ)
    (hγ : ∀ i j, 0 ≤ γ i j)
    (S : ℝ) (hS : 0 ≤ S) (hrow : ∀ i, ∑ j : α, γ i j ≤ S) (hcol : ∀ j, ∑ i : α, γ i j ≤ S)
    (h1 : ∀ i j, ‖star (T i) * T j‖ ≤ γ i j ^ 2) (h2 : ∀ i j, ‖T i * star (T j)‖ ≤ γ i j ^ 2) :
    ‖∑ i : α, T i‖ ≤ S := by
  have hT : ∀ i, ‖T i‖ ≤ S := fun i ↦
    (norm_le_of_norm_star_mul_self_le (T i) (γ i i) (hγ i i) (h1 i i)).trans
      ((Finset.single_le_sum (f := fun j ↦ γ i j) (fun j _ ↦ hγ i j)
        (Finset.mem_univ i)).trans (hrow i))
  refine le_of_pow_two_pow_le ‖∑ i, T i‖ S (Fintype.card α) hS fun k ↦ ?_
  obtain ⟨m', hm'⟩ : ∃ m', 2 ^ k = m' + 1 :=
    ⟨2 ^ k - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [cstar_norm_pow_two_pow_succ, sum_mul_star_sum, pow_sum_eq_sum_words, hm',
    sum_ofFn_succ m' (fun l ↦ (l.map (pairOp T)).prod)]
  calc ‖∑ p : α × α, ∑ w : Fin m' → α × α, ((p :: List.ofFn w).map (pairOp T)).prod‖
      ≤ ∑ p : α × α, ‖∑ w : Fin m' → α × α, ((p :: List.ofFn w).map (pairOp T)).prod‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : α × α, ∑ w : Fin m' → α × α, ‖((p :: List.ofFn w).map (pairOp T)).prod‖ :=
        Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _
    _ ≤ ∑ p : α × α, ∑ w : Fin m' → α × α, S * chain γ (p :: List.ofFn w) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun w _ ↦
          norm_word_le T γ hγ S hS hT h1 h2 p (List.ofFn w)
    _ = S * ∑ w : Fin (m' + 1) → α × α, chain γ (List.ofFn w) := by
        rw [sum_ofFn_succ m' (chain γ)]
        simp only [Finset.mul_sum]
    _ ≤ S * ((Fintype.card α : ℝ) * S ^ (2 * m' + 1)) :=
        mul_le_mul_of_nonneg_left (sum_chain_le γ hγ S hS hrow hcol m') hS
    _ = (Fintype.card α : ℝ) * S ^ 2 ^ (k + 1) := by
        rw [show 2 ^ (k + 1) = 2 * (m' + 1) by rw [pow_succ, hm']; omega]
        ring

/-- The Cotlar-Stein lemma in a C*-algebra: for a finite family with `|T i* T j| ≤ γ i j^2` and
`|T i T j*| ≤ γ i j^2` for nonnegative `γ` and `S`, and row sums of `γ` at most `S`, the sum has
norm at most `S`. No column bound is needed: since `‖star x‖ = ‖x‖`, both hypotheses also hold for
`min (γ i j) (γ j i)`, whose row and column sums are bounded by the row sums of `γ`. -/
theorem cstar_cotlarStein [Fintype α] (T : α → A) (γ : α → α → ℝ) (hγ : ∀ i j, 0 ≤ γ i j)
    (S : ℝ) (hS : 0 ≤ S) (hrow : ∀ i, ∑ j : α, γ i j ≤ S)
    (h1 : ∀ i j, ‖star (T i) * T j‖ ≤ γ i j ^ 2) (h2 : ∀ i j, ‖T i * star (T j)‖ ≤ γ i j ^ 2) :
    ‖∑ i : α, T i‖ ≤ S := by
  have hsq : ∀ i j {x : ℝ}, x ≤ γ i j ^ 2 → x ≤ γ j i ^ 2 → x ≤ min (γ i j) (γ j i) ^ 2 :=
    fun i j x ha hb ↦ by rcases min_choice (γ i j) (γ j i) with h | h <;> rw [h] <;> assumption
  refine cstar_cotlarStein_aux T (fun i j ↦ min (γ i j) (γ j i))
    (fun i j ↦ le_min (hγ i j) (hγ j i)) S hS
    (fun i ↦ (Finset.sum_le_sum fun j _ ↦ min_le_left _ _).trans (hrow i))
    (fun j ↦ (Finset.sum_le_sum fun i _ ↦ min_le_right _ _).trans (hrow j))
    (fun i j ↦ hsq i j (h1 i j) ?_) (fun i j ↦ hsq i j (h2 i j) ?_)
  · rw [← norm_star, star_mul, star_star]
    exact h1 j i
  · rw [← norm_star, star_mul, star_star]
    exact h2 j i

end CStar

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Cotlar-Stein lemma for a finite family of bounded operators on a complex Hilbert space:
almost orthogonality `|T i* T j|, |T i T j*| ≤ γ i j^2` for nonnegative `γ` and `S`, with row sums
of `γ` at most `S`, gives `|Σ T i| ≤ S`. -/
theorem cotlarStein {ι : Type*} (s : Finset ι) (T : ι → (H →L[ℂ] H)) (γ : ι → ι → ℝ)
    (hγ : ∀ i j, 0 ≤ γ i j) (S : ℝ) (hS : 0 ≤ S)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, γ i j ≤ S)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, ‖(T i).adjoint ∘L (T j)‖ ≤ γ i j ^ 2)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, ‖(T i) ∘L (T j).adjoint‖ ≤ γ i j ^ 2) :
    ‖∑ i ∈ s, T i‖ ≤ S := by
  have key := cstar_cotlarStein (A := H →L[ℂ] H) (α := ↥s) (fun a ↦ T a) (fun a b ↦ γ a b)
    (fun a b ↦ hγ a b) S hS
    (fun a ↦ by rw [Finset.sum_coe_sort s (fun j ↦ γ (a : ι) j)]; exact hrow a a.property)
    (fun a b ↦ h1 a a.property b b.property) (fun a b ↦ h2 a a.property b b.property)
  rw [← Finset.sum_coe_sort s T]
  exact key

end Hilbert

end BoussinesqBlowup.Lit.CalderonZygmund

end
