/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Coefficient estimates for the natural-axis norm

The weights `aαβ` of (B.4) satisfy the weight inequalities used in the proof of Lemma B.1. Each
weight splits into an analytic core and two square-decay factors. The convolution estimate behind
(B.7), the binomial comparison (B.8) and the two weight ratios (B.9) and (B.10) follow. Products are
finite coefficient convolutions with the Leibniz binomial factors. The mixed derivative estimate is
proved after the radial inverse, and no boundedness of either differentiation operator on its own is
assumed.

## Main definitions

* `weight`: the coefficient weight `aαβ` of (B.4).
* `jetProduct`: radial convolution with the parameter Leibniz coefficients.
* `radialDivisor`: the divisor `(n + 1)(n + r)` of the regular inverse `J_r`.
* `regularInverseJet`: the coefficients of the zero-datum inverse of `Y f'' + r f'`.

## Main results

* `squareDecay_convolution_le`: the convolution constant behind (B.7) is at most eight.
* `weight_radial_shift`: a radial shift costs at most the factor `80` of (B.9).
* `productWeightSum_le`: the algebra constant `64`.
* `jetProduct_bound`: the uniform coefficient product bound.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma B.1: the estimates (B.7) to (B.10) for the weights `aαβ` of (B.4).
-/

public section

namespace NavierStokes.AxisWeightEstimates

open scoped BigOperators
open Finset Finset.Nat

noncomputable section

/-- The exact coefficient weight printed in the paper. -/
@[expose] def weight (ε : ℝ) (n m : ℕ) : ℝ :=
  (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((n + m).choose m : ℝ) /
    (((n : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2)

/-- The analytic part of the weight, before the two square-decay factors. -/
@[expose] def coreWeight (ε : ℝ) (n m : ℕ) : ℝ :=
  (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((n + m).choose m : ℝ)

/-- The square decay factor `(n + 1)⁻²` of the weight. -/
def squareDecay (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

/-- The weight is the core weight times the square decay in each index. -/
private theorem weight_eq_core_decay (ε : ℝ) (n m : ℕ) :
    weight ε n m = coreWeight ε n m * squareDecay n * squareDecay m := by cas

/-- The square decay factor is positive. -/
private theorem squareDecay_pos (n : ℕ) : 0 < squareDecay n := by cas

/-- The core weight is positive for `ε > 0`. -/
theorem coreWeight_pos {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    0 < coreWeight ε n m := by
  unfold coreWeight
  have hc : 0 < ((n + m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ n + m)
  positivity

/-- The weight is positive for `ε > 0`. -/
theorem weight_pos {ε : ℝ} (hε : 0 < ε) (n m : ℕ) : 0 < weight ε n m := by
  rw [weight_eq_core_decay]
  exact mul_pos (mul_pos (coreWeight_pos hε n m) (squareDecay_pos n)) (squareDecay_pos m)

/-- Consecutive square decay factors differ by at most a factor four. -/
private theorem squareDecay_le_four_succ (n : ℕ) : squareDecay n ≤ 4 * squareDecay (n + 1) := by
  unfold squareDecay
  have h₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h₂ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  rw [show 4 * (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) =
    4 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 by ring]
  rw [div_le_div_iff₀ (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)]
  push_cast
  nlinarith

/-- The one-dimensional convolution constant behind (B.7) is at most eight. Each product is at most
`2 * squareDecay (i + j) * (squareDecay i + squareDecay j)`, and the telescoping majorant
`1 / x ^ 2 ≤ 2 / x - 2 / (x + 1)` bounds the partial sums of `squareDecay` by `2`. -/
private theorem squareDecay_convolution_le (n : ℕ) :
    (∑ ij ∈ antidiagonal n, squareDecay ij.1 * squareDecay ij.2) ≤ 8 * squareDecay n := by
  have hsum : (∑ ij ∈ antidiagonal n, squareDecay ij.1 * squareDecay ij.2) ≤
      ∑ ij ∈ antidiagonal n, 2 * squareDecay n * (squareDecay ij.1 + squareDecay ij.2) := by
    apply Finset.sum_le_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = n := mem_antidiagonal.mp hij
    have hi : 0 < (i : ℝ) + 1 := by positivity
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have hij : 0 < ((i + j : ℕ) : ℝ) + 1 := by positivity
    have hpoly : (((i + j : ℕ) : ℝ) + 1) ^ 2 ≤
        2 * (((i : ℝ) + 1) ^ 2 + ((j : ℝ) + 1) ^ 2) := by
      push_cast
      nlinarith [sq_nonneg ((i : ℝ) - (j : ℝ))]
    have hh := div_le_div_of_nonneg_right hpoly (le_of_lt
      (mul_pos (mul_pos (sq_pos_of_pos hi) (sq_pos_of_pos hj)) (sq_pos_of_pos hij)))
    convert! hh using 1 <;> dsimp only <;> unfold squareDecay <;>
      field_simp [ne_of_gt hi, ne_of_gt hj, ne_of_gt hij]
    ring
  have htel (x : ℝ) (hx : 1 ≤ x) : 1 / x ^ 2 ≤ 2 / x - 2 / (x + 1) := by
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < x + 1 := by linarith
    have hid : 2 / x - 2 / (x + 1) = 2 / (x * (x + 1)) := by grind
    rw [hid, div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx0 hx1)]
    nlinarith
  have hpartial (k : ℕ) :
      (∑ i ∈ Finset.range (k + 1), squareDecay i) ≤ 2 - 2 / ((k : ℝ) + 2) := by
    induction k with
    | zero => norm_num [squareDecay]
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have ht := htel ((k : ℝ) + 2) (by linarith)
        have hid : squareDecay (k + 1) = 1 / ((k : ℝ) + 2) ^ 2 := by cas
        rw [hid]
        push_cast
        ring_nf at ih ht ⊢
        linarith
  have hfirst : (∑ ij ∈ antidiagonal n, squareDecay ij.1) ≤ 2 := by
    rw [sum_antidiagonal_eq_sum_range_succ_mk]
    have hp : 0 ≤ 2 / ((n : ℝ) + 2) := by positivity
    linarith [hpartial n]
  have hsecond : (∑ ij ∈ antidiagonal n, squareDecay ij.2) ≤ 2 := by
    have heq : (∑ ij ∈ antidiagonal n, squareDecay ij.2) =
        ∑ ij ∈ antidiagonal n, squareDecay ij.1 := by
      simpa only [Prod.fst_swap] using
        (sum_antidiagonal_swap (n := n) (f := fun ij ↦ squareDecay ij.1))
    rw [heq]
    exact hfirst
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hd := (squareDecay_pos n).le
  nlinarith

/-- Factorial form used only to prove the exact shift identities. -/
private theorem coreWeight_factorial (ε : ℝ) (n m : ℕ) :
    coreWeight ε n m =
      (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * ((n + m).factorial : ℝ) / (n.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hf : (m.factorial : ℝ) * ((n + m).choose m : ℝ) * (n.factorial : ℝ) =
      ((n + m).factorial : ℝ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n m
    exact_mod_cast (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h)
  apply (eq_div_iff hn).2
  unfold coreWeight
  calc
    _ = (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m *
        ((m.factorial : ℝ) * ((n + m).choose m : ℝ) * (n.factorial : ℝ)) := by ring
    _ = _ := by rw [hf]

/-- A radial shift costs at most the printed factor `4 * 20 = 80`. -/
theorem weight_radial_shift {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    weight ε n m ≤ 80 * weight ε (n + 1) m := by
  have hid : coreWeight ε n m * ((n : ℝ) + m + 1) =
      20 * ((n : ℝ) + 1) * coreWeight ε (n + 1) m := by
    rw [coreWeight_factorial, coreWeight_factorial,
      show n + 1 + m = (n + m) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ne_of_gt hε, hn, hn1]
  have hcore : coreWeight ε n m ≤ 20 * coreWeight ε (n + 1) m := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n : ℝ) + 1)).mp
    nlinarith [coreWeight_pos hε n m]
  rw [weight_eq_core_decay, weight_eq_core_decay]
  calc
    _ ≤ (20 * coreWeight ε (n + 1) m) * (4 * squareDecay (n + 1)) * squareDecay m := by
      apply mul_le_mul_of_nonneg_right _ (squareDecay_pos m).le
      exact mul_le_mul hcore (squareDecay_le_four_succ n)
        (squareDecay_pos n).le (mul_nonneg (by norm_num) (coreWeight_pos hε (n + 1) m).le)
    _ = _ := by ring

/-- Assigning the output radial shift to a parameter-differentiated factor. -/
theorem weight_parameter_radial_shift {ε : ℝ} (hε : 0 < ε) (i k : ℕ) :
    weight ε i (k + 1) ≤ (80 / ε) * ((i : ℝ) + 1) * weight ε (i + 1) k := by
  have hc : 0 ≤ (20 / ε) * ((i : ℝ) + 1) * coreWeight ε (i + 1) k := by cas
  have hsucc : squareDecay (k + 1) ≤ squareDecay k := by
    unfold squareDecay
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [show (0 : ℝ) ≤ k by positivity]
  have hd := mul_le_mul (squareDecay_le_four_succ i) hsucc
    (squareDecay_pos (k + 1)).le (mul_nonneg (by norm_num) (squareDecay_pos (i + 1)).le)
  have hshift : coreWeight ε i (k + 1) =
      (20 / ε) * ((i : ℝ) + 1) * coreWeight ε (i + 1) k := by
    rw [coreWeight_factorial, coreWeight_factorial, show i + 1 + k = i + (k + 1) by omega,
      Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hi : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have he := ne_of_gt hε
    field_simp
  rw [weight_eq_core_decay, hshift, weight_eq_core_decay]
  calc
    _ = ((20 / ε) * ((i : ℝ) + 1) * coreWeight ε (i + 1) k) *
        (squareDecay i * squareDecay (k + 1)) := by ring
    _ ≤ ((20 / ε) * ((i : ℝ) + 1) * coreWeight ε (i + 1) k) *
        (4 * squareDecay (i + 1) * squareDecay k) := mul_le_mul_of_nonneg_left hd hc
    _ = _ := by ring

/-- The finite weight convolution associated with radial multiplication and
the parameter Leibniz rule. -/
def productWeightSum (ε : ℝ) (n m : ℕ) : ℝ :=
  ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
    (m.choose kl.1 : ℝ) * weight ε ij.1 kl.1 * weight ε ij.2 kl.2

/-- The uniform algebra constant `64`, with finite sums, in place of the constant `C_sq²` of the
paper. Vandermonde's identity gives the Leibniz bound (B.8) on the core weights, and
`squareDecay_convolution_le` bounds each of the two square-decay convolutions by `8`. -/
private theorem productWeightSum_le {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    productWeightSum ε n m ≤ 64 * weight ε n m := by
  have hterm (i j k l : ℕ) :
      ((k + l).choose k : ℝ) * weight ε i k * weight ε j l ≤
        coreWeight ε (i + j) (k + l) * (squareDecay i * squareDecay j) *
          (squareDecay k * squareDecay l) := by
    have hcore : ((k + l).choose k : ℝ) * coreWeight ε i k * coreWeight ε j l ≤
          coreWeight ε (i + j) (k + l) := by
      have hc : ((i + k).choose k : ℝ) * ((j + l).choose l : ℝ) ≤
          (((i + j) + (k + l)).choose (k + l) : ℝ) := by
        have h := Finset.single_le_sum (fun p (_ : p ∈ antidiagonal (k + l)) ↦
          Nat.zero_le ((i + k).choose p.1 * (j + l).choose p.2))
          (show (k, l) ∈ antidiagonal (k + l) from mem_antidiagonal.mpr rfl)
        rw [← Nat.add_choose_eq, show i + k + (j + l) = i + j + (k + l) by omega] at h
        exact_mod_cast h
      have hfac : ((k + l).choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) =
          ((k + l).factorial : ℝ) := by
        have h := Nat.add_choose_mul_factorial_mul_factorial l k
        rw [Nat.add_comm l k, Nat.mul_right_comm] at h
        exact_mod_cast h
      have hnonneg : 0 ≤ (1 / 20 : ℝ) ^ (i + j) * (ε⁻¹) ^ (k + l) *
          ((k + l).factorial : ℝ) := by positivity
      calc
        _ = ((1 / 20 : ℝ) ^ (i + j) * (ε⁻¹) ^ (k + l) * ((k + l).factorial : ℝ)) *
            (((i + k).choose k : ℝ) * ((j + l).choose l : ℝ)) := by
          rw [← hfac]
          unfold coreWeight
          rw [pow_add, pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hnonneg
    have hd : 0 ≤ squareDecay i * squareDecay j * squareDecay k * squareDecay l := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (squareDecay_pos i).le
        (squareDecay_pos j).le) (squareDecay_pos k).le) (squareDecay_pos l).le
    calc
      _ = (((k + l).choose k : ℝ) * coreWeight ε i k * coreWeight ε j l) *
          (squareDecay i * squareDecay j * squareDecay k * squareDecay l) := by
        rw [weight_eq_core_decay, weight_eq_core_decay]
        ring
      _ ≤ coreWeight ε (i + j) (k + l) *
          (squareDecay i * squareDecay j * squareDecay k * squareDecay l) :=
        mul_le_mul_of_nonneg_right hcore hd
      _ = _ := by ring
  have hsum : productWeightSum ε n m ≤
      ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
        coreWeight ε n m * (squareDecay ij.1 * squareDecay ij.2) *
          (squareDecay kl.1 * squareDecay kl.2) := by
    apply Finset.sum_le_sum
    intro ij hij
    apply Finset.sum_le_sum
    intro kl hkl
    have h := hterm ij.1 ij.2 kl.1 kl.2
    rw [mem_antidiagonal.mp hij, mem_antidiagonal.mp hkl] at h
    exact h
  have hfactor :
      (∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
        coreWeight ε n m * (squareDecay ij.1 * squareDecay ij.2) *
          (squareDecay kl.1 * squareDecay kl.2)) =
      coreWeight ε n m *
        (∑ ij ∈ antidiagonal n, squareDecay ij.1 * squareDecay ij.2) *
        (∑ kl ∈ antidiagonal m, squareDecay kl.1 * squareDecay kl.2) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfactor] at hsum
  have hm0 : 0 ≤ ∑ kl ∈ antidiagonal m, squareDecay kl.1 * squareDecay kl.2 :=
    Finset.sum_nonneg (fun kl _ ↦ mul_nonneg (squareDecay_pos _).le (squareDecay_pos _).le)
  have hprod := mul_le_mul (squareDecay_convolution_le n) (squareDecay_convolution_le m)
    hm0 (mul_nonneg (by norm_num) (squareDecay_pos n).le)
  calc
    _ ≤ coreWeight ε n m *
        ((∑ ij ∈ antidiagonal n, squareDecay ij.1 * squareDecay ij.2) *
        (∑ kl ∈ antidiagonal m, squareDecay kl.1 * squareDecay kl.2)) := by
      simpa only [mul_assoc] using hsum
    _ ≤ coreWeight ε n m * ((8 * squareDecay n) * (8 * squareDecay m)) :=
      mul_le_mul_of_nonneg_left hprod (coreWeight_pos hε n m).le
    _ = _ := by rw [weight_eq_core_decay]; ring

/-- Radial convolution with the parameter Leibniz coefficients. -/
@[expose] def jetProduct (f g : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
    (m.choose kl.1 : ℝ) * f ij.1 kl.1 * g ij.2 kl.2

/-- A bilinear term with weighted factor bounds is bounded by the product of the bounds and weights.
-/
theorem abs_bilinear_term_le (a x y wx wy F G : ℝ)
    (ha : 0 ≤ a) (hF : 0 ≤ F) (hwx : 0 ≤ wx)
    (hx : |x| ≤ F * wx) (hy : |y| ≤ G * wy) :
    |a * x * y| ≤ (F * G) * (a * wx * wy) := by
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  calc
    a * |x| * |y| = a * (|x| * |y|) := by ring
    _ ≤ a * ((F * wx) * (G * wy)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hx hy (abs_nonneg y) (mul_nonneg hF hwx)) ha
    _ = _ := by ring

/-- A double sum is bounded termwise. -/
theorem abs_double_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f M : ι → κ → ℝ) (h : ∀ i ∈ s, ∀ k ∈ t, |f i k| ≤ M i k) :
    |∑ i ∈ s, ∑ k ∈ t, f i k| ≤ ∑ i ∈ s, ∑ k ∈ t, M i k :=
  (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
    (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h i hi)))

/-- Uniform coefficient product bound, requiring only the coefficient
bounds on the two input arrays. -/
theorem jetProduct_bound {ε F G : ℝ} (hε : 0 < ε) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (f g : ℕ → ℕ → ℝ)
    (hf : ∀ n m, |f n m| ≤ F * weight ε n m)
    (hg : ∀ n m, |g n m| ≤ G * weight ε n m) (n m : ℕ) :
    |jetProduct f g n m| ≤ 64 * F * G * weight ε n m := by
  have hsum : |jetProduct f g n m| ≤
      ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
        (F * G) * ((m.choose kl.1 : ℝ) * weight ε ij.1 kl.1 * weight ε ij.2 kl.2) := by
    apply abs_double_sum_le
    intro ij _ kl _
    exact abs_bilinear_term_le _ _ _ _ _ _ _ (Nat.cast_nonneg _) hF
      (weight_pos hε _ _).le (hf _ _) (hg _ _)
  have hfactor :
      (∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
        (F * G) * ((m.choose kl.1 : ℝ) * weight ε ij.1 kl.1 * weight ε ij.2 kl.2)) =
      (F * G) * productWeightSum ε n m := by
    simp only [productWeightSum, Finset.mul_sum]
  rw [hfactor] at hsum
  calc
    _ ≤ (F * G) * productWeightSum ε n m := hsum
    _ ≤ (F * G) * (64 * weight ε n m) :=
      mul_le_mul_of_nonneg_left (productWeightSum_le hε n m) (mul_nonneg hF hG)
    _ = _ := by ring

/-- The divisor `(n + 1)(n + r)` of the regular inverse `J_r` in (B.5). -/
@[expose] def radialDivisor (r n : ℕ) : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + r)

/-- The radial divisor is positive for `r ≥ 1`. -/
theorem radialDivisor_pos {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : 0 < radialDivisor r n := by
  unfold radialDivisor
  positivity

/-- The extra parameter and dot factors fit inside the regular radial divisor. -/
theorem mixed_factors_le_divisor {r n i j : ℕ} (hr : 1 ≤ r) (hij : i + j = n) :
    ((i : ℝ) + 1) * (j : ℝ) ≤ radialDivisor r n := by
  have hi : i + 1 ≤ n + 1 := by omega
  have hj : j ≤ n + r := by omega
  unfold radialDivisor
  exact_mod_cast Nat.mul_le_mul hi hj

/-- The weighted convolution sum for a product whose first factor is shifted up one radial degree.
-/
@[expose] def shiftedProductWeightSum (ε : ℝ) (n m : ℕ) : ℝ :=
  ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
    (m.choose kl.1 : ℝ) * weight ε (ij.1 + 1) kl.1 * weight ε ij.2 kl.2

/-- The shifted product weight sum is at most `64` times the shifted weight. -/
theorem shiftedProductWeightSum_le {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    shiftedProductWeightSum ε n m ≤ 64 * weight ε (n + 1) m := by
  have hsub : shiftedProductWeightSum ε n m ≤ productWeightSum ε (n + 1) m := by
    unfold productWeightSum
    rw [sum_antidiagonal_succ]
    change shiftedProductWeightSum ε n m ≤ _ + shiftedProductWeightSum ε n m
    apply le_add_of_nonneg_left
    apply Finset.sum_nonneg
    intro kl _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_pos hε _ _).le)
      (weight_pos hε _ _).le
  exact hsub.trans (productWeightSum_le hε (n + 1) m)

/-- Coefficients of the regular zero-datum inverse of `Y f'' + r f'`. -/
@[expose] def regularInverseJet (r : ℕ) (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, m => f n m / radialDivisor r n

/-- The radial divisor is at least one for `r ≥ 1`. -/
theorem radialDivisor_ge_one {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : 1 ≤ radialDivisor r n := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ha : (1 : ℝ) ≤ n + 1 := by linarith
  have hb : (1 : ℝ) ≤ n + r := by linarith
  simpa only [one_mul, radialDivisor] using
    (mul_le_mul ha hb (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (n : ℝ) + 1))

end

end NavierStokes.AxisWeightEstimates
