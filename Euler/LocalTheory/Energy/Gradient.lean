/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Sobolev.Gradient.Products
public import Euler.LocalTheory.Energy.Tame
import CAS.CEGA

/-!
# The `H³` energy inequality with `‖∇u‖_∞`

The order-three case of (5.2) is `d/dt ‖u‖²_{H³} ≤ C ‖∇u‖_∞ ‖u‖²_{H³}`. The pressure term and the
undifferentiated transport term cancel in each word pairing. The remaining commutator products are
bounded by `‖∇u‖_∞` times the `H³` word bound, which is the interpolation step of §5.1 at order
three.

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

/-- A differentiated advection product `∂^a ((∂^w u) · ∇ ∂^v u)` with `|w| ≥ 1` and total order at
most three is bounded by `2^{|a|} · 27 K N`, where `K` bounds `∇u` and `N` is an `H³` word
bound. -/
private theorem gradientSup_advection_outer (A : SmoothL2Field ℝ^3) (K N : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hN : WordBound 3 N A)
    {n k l : ℕ} (hk : 1 ≤ k) (horder : n + k + l ≤ 3)
    (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) :
    ‖(wordField (advectionField (wordField A w) (wordField A v)) a).toLp‖ ≤
      27 * (2 : ℝ) ^ n * K * N :=
  (advection_outer_le (wordField A w) (wordField A v) a ((2 : ℝ) ^ n * 9 * K * N) fun i ↦ by
      simpa only [wordField_cons] using gradient_tame_outer_product A K N hK hN hk
        (by omega : 1 ≤ l + 1) (by omega : n + k + (l + 1) ≤ 4) a w (Fin.cons i v) i).trans_eq
    (by ring)

/-- The transport commutator of a word of length `n` is bounded by `27 (2ⁿ - 1) K N`. -/
private theorem gradient_transportCommutator (A : SmoothL2Field ℝ^3) (K N : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hN : WordBound 3 N A)
    {n : ℕ} (hn : n ≤ 3) (w : Fin n → Fin 3) :
    ‖(transportCommutator A A w).toLp‖ ≤ 27 * ((2 : ℝ) ^ n - 1) * K * N := by
  have h := transportCommutator_word_bound_of_advection A A 3 (27 * K * N)
    (fun {k l} horder a i v ↦ by
      simpa only [wordField_cons, wordField_zero, mul_assoc, mul_left_comm, mul_comm] using
        gradientSup_advection_outer A K N hK hN (by norm_num : 1 ≤ 1)
          horder a (Fin.cons i Fin.elim0) v)
    (by simpa only [Nat.add_zero] using hn) w Fin.elim0
  simpa only [wordField_zero, mul_assoc, mul_left_comm, mul_comm] using h

/-- The constant `54 ∑_{n ≤ 3} 6ⁿ` in the order-three energy inequality. -/
def gradientEnergyConstant : ℝ := 54 * (∑ n ∈ range 4, (6 : ℝ) ^ n)

/-- The gradient energy constant is nonnegative. -/
theorem gradientEnergyConstant_nonneg : 0 ≤ gradientEnergyConstant := by cas

/-- Each word pairing of the Euler right-hand side is at most `27 · 2ⁿ K ‖u‖²_{H³}`. -/
private theorem eulerRhs_word_gradient (A P : SmoothL2Field ℝ^3) (K : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hdiv : ∀ x, EulerSmoothLimit.divergence A.field x = 0)
    (hA : A.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace)
    {n : ℕ} (hn : n ≤ 3) (w : Fin n → Fin 3) :
    ⟪(wordField A w).toLp, (wordField (eulerRhs A P) w).toLp⟫_ℝ ≤
      27 * (2 : ℝ) ^ n * K * wordEnergy 3 A := by
  let X := Real.sqrt (wordEnergy 3 A)
  have hx : X ^ 2 = wordEnergy 3 A := Real.sq_sqrt (wordEnergy_nonneg 3 A)
  have hN : WordBound 3 X A := wordBound_sqrt_energy 3 A
  have hb := gradient_transportCommutator A K X hK hN hn w
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ A.field 0)).trans (hK 0)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hb' : ‖(transportCommutator A A w).toLp‖ ≤ 27 * (2 : ℝ) ^ n * K * X := by nlinarith
  rw [eulerRhs_pairing A P hdiv hA hP w]
  calc
    _ ≤ |⟪(transportCommutator A A w).toLp, (wordField A w).toLp⟫_ℝ| := neg_le_abs _
    _ ≤ ‖(transportCommutator A A w).toLp‖ * ‖(wordField A w).toLp‖ := abs_real_inner_le_norm _ _
    _ ≤ (27 * (2 : ℝ) ^ n * K * X) * X :=
      mul_le_mul hb' (hN n hn w) (norm_nonneg _) (by positivity)
    _ = 27 * (2 : ℝ) ^ n * K * wordEnergy 3 A := by rw [← hx]; ring

/-- The order-three energy inequality `E₃' ≤ C K E₃` with `K` a bound for `‖∇u‖_∞`. -/
theorem h3_energy_gradient (A P : SmoothL2Field ℝ^3) (K : ℝ)
    (hK : ∀ x, ‖fderiv ℝ A.field x‖ ≤ K) (hdiv : ∀ x, EulerSmoothLimit.divergence A.field x = 0)
    (hA : A.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace) :
    integerEnergyProduction 3 A (eulerRhs A P) ≤
      gradientEnergyConstant * K * wordEnergy 3 A := by
  have h := integerEnergyProduction_le_of_word_bound 3 A (eulerRhs A P) 2
    (27 * K * wordEnergy 3 A)
    (fun {n} hn w ↦ by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        eulerRhs_word_gradient A P K hK hdiv hA hP hn w)
  simp only [show (3 : ℝ) * 2 = 6 by norm_num] at h
  exact h.trans_eq (by unfold gradientEnergyConstant; ring)

end EulerOrdinarySobolev
