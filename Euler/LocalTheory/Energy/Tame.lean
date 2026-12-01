/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Sobolev.Word.Constraints

import Euler.LocalTheory.Sobolev.TameProduct
public import Euler.LocalTheory.Energy.H3.Basic

/-!
# The tame energy inequality at integer order

At order `m ≥ 3` the estimate (5.2) holds with an `H³` coefficient: `d/dt E_m ≤ C_m ‖u‖_{H³} E_m`.
The pressure and the top transport term cancel in every word pairing. The remaining commutator
products are bounded by the `L²` interpolation of derivative words.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal Finset
open scoped ContDiff

/-- A differentiated advection product `∂^a ((∂^w u) · ∇ ∂^v u)` with `|w| ≥ 1` and total order at
most `m` is bounded by `3 · 2^{|a|} C_P M N`, with `M` an `H³` and `N` an `H^m` word bound. -/
private theorem tame_advection_outer (A : SmoothL2Field ℝ^3) (m : ℕ) (hm : 3 ≤ m) (M N : ℝ)
    (hM : WordBound 3 M A) (hN : WordBound m N A)
    {n k l : ℕ} (hk : 1 ≤ k) (horder : n + k + l ≤ m)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) :
    ‖(wordField (advectionField (wordField A w) (wordField A v)) a).toLp‖ ≤
      3 * (2 : ℝ) ^ n * h3ProductConstant * M * N :=
  (advection_outer_le (wordField A w) (wordField A v) a
    ((2 : ℝ) ^ n * h3ProductConstant * M * N) fun i ↦ by
      simpa only [wordField_cons] using tame_outer_product A m hm M N hM hN hk
        (by omega : 1 ≤ l + 1) (by omega : n + k + (l + 1) ≤ m + 1) a w (Fin.cons i v)
        i).trans_eq
    (by ring)

/-- The transport commutator of a word of length `n ≤ m` is bounded by `3 (2ⁿ - 1) C_P M N`. -/
private theorem tame_transportCommutator (A : SmoothL2Field ℝ^3) (m : ℕ) (hm : 3 ≤ m)
    (M N : ℝ) (hM : WordBound 3 M A) (hN : WordBound m N A)
    {n : ℕ} (hn : n ≤ m) (w : Fin n → Fin 3) :
    ‖(transportCommutator A A w).toLp‖ ≤
      3 * ((2 : ℝ) ^ n - 1) * h3ProductConstant * M * N := by
  have h := transportCommutator_word_bound_of_advection A A m (3 * h3ProductConstant * M * N)
    (fun {k l} horder a i v ↦ by
      simpa only [wordField_cons, wordField_zero, mul_assoc, mul_left_comm, mul_comm] using
        tame_advection_outer A m hm M N hM hN (by norm_num : 1 ≤ 1)
          horder a (Fin.cons i Fin.elim0) v)
    (by simpa only [Nat.add_zero] using hn) w Fin.elim0
  simpa only [wordField_zero, mul_assoc, mul_left_comm, mul_comm] using h

/-- The Euler right-hand side `-(A · ∇) A - P`. -/
@[expose] def eulerRhs (A P : SmoothL2Field ℝ^3) : SmoothL2Field ℝ^3 :=
  fieldNeg (addField (advectionField A A) P)

/-- The pointwise formula for the Euler right-hand side. -/
theorem eulerRhs_field (A P : SmoothL2Field ℝ^3) (x : ℝ^3) :
    (eulerRhs A P).field x = -fderiv ℝ A.field x (A.field x) - P.field x := by
  simp only [eulerRhs, fieldNeg_field, addField_field, advectionField_field]
  abel

/-- The pressure and the top transport term drop out of each word pairing, leaving the
transport commutator. -/
theorem eulerRhs_pairing (A P : SmoothL2Field ℝ^3)
    (hdiv : ∀ x, EulerSmoothLimit.divergence A.field x = 0)
    (hA : A.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace)
    {n : ℕ} (w : Fin n → Fin 3) :
    ⟪(wordField A w).toLp, (wordField (eulerRhs A P) w).toLp⟫_ℝ =
      -⟪(transportCommutator A A w).toLp, (wordField A w).toLp⟫_ℝ := by
  have ht : ⟪(wordField A w).toLp, (wordField (advectionField A A) w).toLp⟫_ℝ =
      ⟪(transportCommutator A A w).toLp, (wordField A w).toLp⟫_ℝ := by
    rw [real_inner_comm, transportCommutator, toLp_fieldSub, inner_sub_left,
      advection_inner_zero A (wordField A w) hdiv, sub_zero]
  have hp : ⟪(wordField A w).toLp, (wordField P w).toLp⟫_ℝ=0 := by
    rw [real_inner_comm]
    exact word_pressure_pairing_zero P A hP hA w
  simp only [eulerRhs, wordField_neg, wordField_add, toLp_fieldNeg, toLp_addField,
    inner_neg_right, inner_add_right, ht, hp, add_zero]

/-- The constant `6 C_P ∑_{n ≤ m} 6ⁿ` in the order-`m` energy inequality. -/
def tameEnergyConstant (m : ℕ) : ℝ :=
  6 * h3ProductConstant * (∑ n ∈ range (m + 1), (6 : ℝ) ^ n)

/-- The tame energy constant is nonnegative. -/
theorem tameEnergyConstant_nonneg (m : ℕ) : 0 ≤ tameEnergyConstant m :=
  mul_nonneg (mul_nonneg (by norm_num) h3ProductConstant_nonneg)
    (sum_nonneg (fun _ _ ↦ by positivity))

/-- Summing a geometric word estimate combines its growth factor with the `3^n`
coordinate words of each order. -/
theorem integerEnergyProduction_le_of_word_bound (m : ℕ) (A Q : SmoothL2Field ℝ^3)
    (r C : ℝ)
    (hbound : ∀ {n : ℕ}, n ≤ m → ∀ w : Fin n → Fin 3,
      ⟪(wordField A w).toLp, (wordField Q w).toLp⟫_ℝ ≤ r ^ n * C) :
    integerEnergyProduction m A Q ≤ 2 * (∑ n ∈ range (m + 1), (3 * r) ^ n) * C := by
  have hs : (∑ n ∈ range (m + 1), ∑ w : Fin n → Fin 3,
      ⟪(wordField A w).toLp, (wordField Q w).toLp⟫_ℝ) ≤
        ∑ n ∈ range (m + 1), (3 : ℝ) ^ n * (r ^ n * C) := by
    apply sum_le_sum
    intro n hn
    calc
      _ ≤ ∑ _w : Fin n → Fin 3, r ^ n * C :=
        sum_le_sum (fun w _ ↦ hbound (by have := mem_range.mp hn; omega) w)
      _ = _ := by simp
  have hp (n : ℕ) : (3 : ℝ) ^ n * (r ^ n * C) = (3 * r) ^ n * C := by ring
  simp_rw [hp] at hs
  rw [← sum_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- Each word pairing of the Euler right-hand side is at most `3 · 2ⁿ C_P M E_m`. -/
private theorem eulerRhs_word_tame (A P : SmoothL2Field ℝ^3) (m : ℕ) (hm : 3 ≤ m)
    (M : ℝ) (hM : WordBound 3 M A) (hdiv : ∀ x, EulerSmoothLimit.divergence A.field x = 0)
    (hA : A.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace)
    {n : ℕ} (hn : n ≤ m) (w : Fin n → Fin 3) :
    ⟪(wordField A w).toLp, (wordField (eulerRhs A P) w).toLp⟫_ℝ ≤
      3 * (2 : ℝ) ^ n * h3ProductConstant * M * wordEnergy m A := by
  let X := Real.sqrt (wordEnergy m A)
  have hx : X ^ 2 = wordEnergy m A := Real.sq_sqrt (wordEnergy_nonneg m A)
  have hN : WordBound m X A := wordBound_sqrt_energy m A
  have hb := tame_transportCommutator A m hm M X hM hN hn w
  have hM0 := wordBound_nonneg hM
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hc := h3ProductConstant_nonneg
  have hb' : ‖(transportCommutator A A w).toLp‖ ≤ 3 * (2 : ℝ) ^ n * h3ProductConstant * M * X := by
    apply hb.trans
    have hcoef : 3 * ((2 : ℝ) ^ n - 1) ≤ 3 * (2 : ℝ) ^ n := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hc) hM0) hX
  rw [eulerRhs_pairing A P hdiv hA hP w]
  calc
    _ ≤ |⟪(transportCommutator A A w).toLp, (wordField A w).toLp⟫_ℝ| := neg_le_abs _
    _ ≤ ‖(transportCommutator A A w).toLp‖ * ‖(wordField A w).toLp‖ := abs_real_inner_le_norm _ _
    _ ≤ (3 * (2 : ℝ) ^ n * h3ProductConstant * M * X) * X :=
      mul_le_mul hb' (hN n hn w) (norm_nonneg _) (by positivity)
    _ = 3 * (2 : ℝ) ^ n * h3ProductConstant * M * wordEnergy m A := by rw [← hx]; ring

/-- The tame energy inequality: the order-`m` energy production of the Euler right-hand side is
at most `C_m M E_m`. -/
theorem integer_energy_tame (A P : SmoothL2Field ℝ^3) (m : ℕ) (hm : 3 ≤ m)
    (M : ℝ) (hM : WordBound 3 M A) (hdiv : ∀ x, EulerSmoothLimit.divergence A.field x = 0)
    (hA : A.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace) :
    integerEnergyProduction m A (eulerRhs A P) ≤ tameEnergyConstant m * M * wordEnergy m A := by
  have h := integerEnergyProduction_le_of_word_bound m A (eulerRhs A P) 2
    (3 * h3ProductConstant * M * wordEnergy m A)
    (fun {n} hn w ↦ by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        eulerRhs_word_tame A P m hm M hM hdiv hA hP hn w)
  simp only [show (3 : ℝ) * 2 = 6 by norm_num] at h
  exact h.trans_eq (by unfold tameEnergyConstant; ring)

end EulerOrdinarySobolev
