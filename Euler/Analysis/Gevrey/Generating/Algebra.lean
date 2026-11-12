/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Composition.Partitions
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial majorants for Faà di Bruno sums

Taylor coefficients weighted by `1/(n!)²` are collected into polynomials `∑ aⱼ Xʲ` with nonnegative
coefficients. Nonnegative coefficients are preserved by products, powers and composition, and the
scalar Faà di Bruno sum of two such polynomials is the polynomial composition. The factor `q! ∏ jᵢ!
/ n! ≤ 1` of (3.56) controls the passage from derivative words to these polynomials. They are
auxiliary scalar objects.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

open scoped BigOperators ContDiff Polynomial

namespace Euler.GevreyGeneratingAlgebra

open Euler.GevreyComposition

/-- The factorial product of an ordered partition is nonnegative. -/
private lemma factorialProduct_nonneg {n : ℕ} (c : OrderedFinpartition n) :
    0 ≤ factorialProduct c :=
  Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The factorial used by an ordered partition never exceeds the total
factorial.  This is the extra factor available in Gevrey order two. -/
theorem partition_factorial_le {n : ℕ} (c : OrderedFinpartition n) :
    (c.length.factorial : ℝ) * factorialProduct c ≤ n.factorial := by
  induction n with
  | zero =>
      have hc : c = default := Subsingleton.elim _ _
      subst c
      simp [OrderedFinpartition.default_eq, factorialProduct]
  | succ n ih =>
      obtain ⟨⟨d, o⟩, rfl⟩ := (OrderedFinpartition.extendEquiv n).surjective c
      cases o with
      | none =>
          simp only [OrderedFinpartition.extendEquiv_apply,
            OrderedFinpartition.extend_none, OrderedFinpartition.extendLeft_length,
            factorialProduct_extendLeft]
          have hl : (d.length : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ d.length_le
          calc
            _ = ((d.length : ℝ) + 1) * ((d.length.factorial : ℝ) * factorialProduct d) := by
              simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              ring
            _ ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) :=
              mul_le_mul hl (ih d)
                (mul_nonneg (Nat.cast_nonneg _) (factorialProduct_nonneg d)) (by positivity)
            _ = _ := by simp [Nat.factorial_succ]
      | some i =>
          simp only [OrderedFinpartition.extendEquiv_apply,
            OrderedFinpartition.extend_some, OrderedFinpartition.extendMiddle_length,
            factorialProduct_extendMiddle]
          have hl : (d.partSize i : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ (d.partSize_le i)
          calc
            _ = ((d.partSize i : ℝ) + 1) *
                ((d.length.factorial : ℝ) * factorialProduct d) := by ring
            _ ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) :=
              mul_le_mul hl (ih d)
                (mul_nonneg (Nat.cast_nonneg _) (factorialProduct_nonneg d)) (by positivity)
            _ = _ := by simp [Nat.factorial_succ]

/-- The iterated derivative of a polynomial function is the iterated formal derivative. -/
private theorem polynomial_iteratedDeriv (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ p.eval y) x =
      (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv n (fun y ↦ p.eval y) =
          fun y ↦ (Polynomial.derivative^[n] p).eval y := funext ih
      rw [he, Polynomial.deriv, Function.iterate_succ_apply']

/-- The `n`-th derivative of a polynomial at zero is `n!` times its `n`-th coefficient. -/
private theorem polynomial_iteratedDeriv_zero (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun y ↦ p.eval y) 0 = (n.factorial : ℝ) * p.coeff n := by
  rw [polynomial_iteratedDeriv, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

/-- Polynomial functions are smooth. -/
private theorem polynomial_contDiff (p : ℝ[X]) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ p.eval y) :=
  Polynomial.contDiff_aeval p ∞

/-- Exact coefficient version of scalar Faà di Bruno at zero. -/
theorem comp_coefficient (p q : ℝ[X]) (hp : p.coeff 0 = 0) (n : ℕ) :
    (n.factorial : ℝ) * (q.comp p).coeff n =
      ∑ c : OrderedFinpartition n,
        ((c.length.factorial : ℝ) * q.coeff c.length) *
          ∏ i, ((c.partSize i).factorial : ℝ) * p.coeff (c.partSize i) := by
  have hp0 : p.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hp]
  have hc := iteratedDeriv_comp_eq_sum_orderedFinpartition
    ((polynomial_contDiff q).contDiffAt (x := p.eval 0))
    ((polynomial_contDiff p).contDiffAt (x := 0)) (i := n) (by simp)
  have he : (fun y ↦ (q.comp p).eval y) =
      (fun y ↦ q.eval y) ∘ (fun y ↦ p.eval y) := by
    funext y
    simp
  rw [← he, hp0] at hc
  simpa only [polynomial_iteratedDeriv_zero] using hc

/-- A finite scalar polynomial whose constant coefficient is zero. -/
@[expose] def jetPolynomial (N : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc 1 N, Polynomial.monomial j (a j)

/-- The coefficients of the jet polynomial are the given values on `1..N` and zero elsewhere. -/
private theorem jetPolynomial_coeff (N : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (jetPolynomial N a).coeff j = if j ∈ Finset.Icc 1 N then a j else 0 := by
  simp [jetPolynomial, Polynomial.coeff_monomial]

/-- The jet polynomial has zero constant coefficient. -/
@[simp] theorem jetPolynomial_zero (N : ℕ) (a : ℕ → ℝ) :
    (jetPolynomial N a).coeff 0 = 0 := by
  simp [jetPolynomial_coeff]

/-- On `1..N` the jet polynomial has the given coefficients. -/
theorem jetPolynomial_coeff_of_mem (N : ℕ) (a : ℕ → ℝ) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 N) : (jetPolynomial N a).coeff j = a j := by
  simp [jetPolynomial_coeff, hj]

/-- Evaluation of the jet polynomial as a finite sum. -/
theorem jetPolynomial_eval (N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (jetPolynomial N a).eval x = ∑ j ∈ Finset.Icc 1 N, a j * x ^ j := by
  simp only [jetPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- A real polynomial all of whose coefficients are nonnegative. -/
@[expose] def NonnegativeCoefficients (p : ℝ[X]) : Prop := ∀ n, 0 ≤ p.coeff n

/-- The jet polynomial of nonnegative values has nonnegative coefficients. -/
theorem jetPolynomial_nonnegative (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ Finset.Icc 1 N, 0 ≤ a j) :
    NonnegativeCoefficients (jetPolynomial N a) := by
  intro j
  rw [jetPolynomial_coeff]
  split_ifs with hj
  · exact ha j hj
  · exact le_rfl

/-- Products of polynomials with nonnegative coefficients have nonnegative coefficients. -/
private theorem nonnegative_mul {p q : ℝ[X]} (hp : NonnegativeCoefficients p)
    (hq : NonnegativeCoefficients q) : NonnegativeCoefficients (p * q) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp _) (hq _)

/-- Powers of polynomials with nonnegative coefficients have nonnegative coefficients. -/
private theorem nonnegative_pow {p : ℝ[X]} (hp : NonnegativeCoefficients p) (n : ℕ) :
    NonnegativeCoefficients (p ^ n) := by
  induction n with
  | zero => intro j; simp only [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ n ih => simpa only [pow_succ] using nonnegative_mul ih hp

/-- Composition preserves nonnegative coefficients. -/
theorem nonnegative_comp {p q : ℝ[X]} (hp : NonnegativeCoefficients p)
    (hq : NonnegativeCoefficients q) : NonnegativeCoefficients (q.comp p) := by
  intro n
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [Polynomial.coeff_C_mul]
    exact mul_nonneg (hq _) (nonnegative_pow hp j n)

/-- A partial sum of a nonnegative polynomial is bounded by its
evaluation.  No bound on the degree of the composed polynomial is needed. -/
theorem coefficient_sum_le_eval (p : ℝ[X]) (hp : NonnegativeCoefficients p)
    (s : Finset ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ j ∈ s, p.coeff j * x ^ j ≤ p.eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    _ ≤ ∑ j ∈ s ∪ p.support, p.coeff j * x ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun j _ _ ↦ mul_nonneg (hp j) (pow_nonneg hx j))
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro j _ hj
      have hz : p.coeff j = 0 := by grind
      rw [hz, zero_mul]

end Euler.GevreyGeneratingAlgebra
