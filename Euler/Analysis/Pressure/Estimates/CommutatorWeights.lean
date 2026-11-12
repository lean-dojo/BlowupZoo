/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Energy.Weighted.Convolution

public import Euler.Analysis.Pressure.Representatives.UnshiftedPressure

/-!
# Pressure commutators in Gevrey-weighted sums

Up to the cutoff `N`, the weighted sum of the external commutators between a coefficient and the
pressure is at most `2 Rc` times the shifted pressure sum strictly below `N`. The pressure of
order `N` does not appear, which is what lets the pressure estimate close.

## Main definitions

* `Euler.PressureCommutatorWeights.dropZeroth`: a coefficient sequence with its zeroth term
  removed.
* `Euler.PressureCommutatorWeights.delayed`: a sequence shifted up by one index.

## Main results

* `Euler.PressureCommutatorWeights.commutator_weighted_shifted`: the bound for sequences.
* `Euler.H6Pressure.commutatorBlock_weighted_shifted`: the same bound for fixed-Sobolev
  commutator blocks.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.PressureCommutatorWeights

open Finset Euler.PacketWeights Euler.WeightedConvolution Euler.Gevrey Euler.JetProductBounds

/-- Remove the coefficient's zeroth order, which is absent from every commutator. -/
@[expose] def dropZeroth (A : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else A n

/-- Delay a pressure sequence by one order, so that the external radius-loss convolution has
the index of the source. -/
def delayed (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => P n

/-- The positive coefficient sum is a geometric tail, uniformly in its cutoff. -/
theorem positiveCoefficientSum_bound (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hsmall : ρ * Rc ≤ 1 / 2) (N : ℕ) (A : ℕ → ℝ)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2) :
    (∑ l ∈ range (N+1), weight ρ l * dropZeroth A l) ≤ 2*(ρ*Rc) := by
  rw [sum_range_succ']
  simp only [dropZeroth, Nat.add_one_ne_zero, ite_false, ite_true, mul_zero, add_zero]
  calc
    _ ≤ ∑ l ∈ range N, (ρ*Rc)^(l+1) := by
      apply sum_le_sum
      intro l hl
      have h :=
          mul_le_mul_of_nonneg_left (hA (l + 1) (by omega) (by have := mem_range.mp hl; omega))
          (weight_pos hρ (l + 1)).le
      have he : weight ρ (l+1) * (Rc^(l+1)*((l+1).factorial : ℝ)^2) = (ρ*Rc)^(l+1) := by
        unfold weight
        rw [mul_pow]
        field_simp [factorial_cast_ne_zero]
      exact h.trans_eq he
    _ ≤ _ := geometric_tail_le_two_mul (ρ*Rc) (mul_nonneg hρ.le hRc) hsmall N

/-- The delayed pressure sum is exactly the shifted sum strictly below the cutoff. -/
private theorem delayed_weighted_sum (ρ : ℝ) (N : ℕ) (P : ℕ → ℝ) :
    (∑ j ∈ range (N+1), (j : ℝ)*weight ρ j*delayed P j) =
      ∑ j ∈ range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*P j := by
  rw [sum_range_succ']
  simp only [delayed, Nat.cast_zero, zero_mul, add_zero]

/-- The external commutator is controlled by the shifted lower-order pressure sum, without the
pressure of order `N`. -/
private theorem commutator_weighted_shifted (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hsmall : ρ * Rc ≤ 1 / 2) (N : ℕ) (A P : ℕ → ℝ)
    (hA0 : ∀ l, 0 ≤ A l) (hP : ∀ l, 0 ≤ P l)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2) :
    (∑ n ∈ range (N+1), weight ρ n * commutatorConvolution A P n) ≤
      2*Rc * ∑ j ∈ range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*P j := by
  have ha : ∀ l, 0 ≤ dropZeroth A l :=
      fun l ↦ by unfold dropZeroth; split <;> first | exact le_rfl | exact hA0 l
  have hp : ∀ l, 0 ≤ delayed P l := by
    intro l; cases l with | zero => exact le_rfl | succ l => exact hP l
  have he : (∑ n ∈ range (N+1), weight ρ n * commutatorConvolution A P n) =
      ∑ n ∈ range (N+1), ∑ l ∈ range n,
        weight ρ n * (n.choose (l+1) : ℝ) * dropZeroth A (l+1) * delayed P (n-l) := by
    simp only [commutatorConvolution_eq_sum, mul_sum]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro l hl
    have hn : n-l = (n-(l+1))+1 := by have := mem_range.mp hl; omega
    rw [hn]
    simp only [dropZeroth, Nat.add_one_ne_zero, ite_false, delayed]
    ring
  rw [he]
  have h := external_commutator_sum ρ hρ N (dropZeroth A) (delayed P) ha hp
  rw [delayed_weighted_sum] at h
  have hs : 0 ≤ ∑ j ∈ range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*P j :=
    sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_pos hρ _).le) (hP j)
  exact h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (positiveCoefficientSum_bound ρ Rc hρ hRc hsmall N A hA)
      (inv_nonneg.mpr hρ.le)) hs).trans_eq (by field_simp [hρ.ne']))

end Euler.PressureCommutatorWeights

namespace Euler.H6Pressure

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.SpatialSobolevInverse
  Euler.JetProductBounds Euler.PacketWeights

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

/-- The fixed-Sobolev external coefficient commutator has a bound using only the shifted
pressure below the cutoff. -/
theorem commutatorBlock_weighted_shifted {s q : ℕ}
    {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : Euler.SpatialSobolevInverse.CoefficientJet period directions s A)
    (P : Euler.SpatialSobolevInverse.SpatialJet period directions s p)
    (N : ℕ) (hN : N + q ≤ s) (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hsmall : ρ * Rc ≤ 1 / 2)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K q l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2) :
    (∑ n ∈ Finset.range (N+1), weight ρ n * commutatorBlock K P q n) ≤
      2*Rc * ∑ j ∈ Finset.range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*blockNorm period P q j := by
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) (fun n hn ↦
    mul_le_mul_of_nonneg_left
        (commutatorBlock_bound K P (by have := Finset.mem_range.mp hn; omega : n + q ≤ s))
      (weight_pos hρ n).le)
  exact h.trans (Euler.PressureCommutatorWeights.commutator_weighted_shifted ρ Rc hρ hRc hsmall N
    (coefficientBlock period K q) (blockNorm period P q)
    (fun _ ↦ coefficientBlock_nonneg K) (fun _ ↦ blockNorm_nonneg P) hcoeff)

end Euler.H6Pressure
