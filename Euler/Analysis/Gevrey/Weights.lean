/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Choose.Cast
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Gevrey-two weights

The correction energy of §3.6 of the Euler paper is weighted by
`w_n = ρ^n / (n!)²` with a slowly decreasing radius `ρ`. Two exact weight
identities make the derivative count close. The shifted ratio
`(j+1) w_{j+1} C(j,l) / (w_l (j-l+1) w_{j-l+1}) = C(j+1,l)⁻¹ ≤ 1` is the one
displayed after (3.54), and the external-commutator ratio compares the
weight at pressure order `j` with the weight at order `j - l` in the
commutator terms of (3.49). Both are written with `j + l` in place of the
truncated natural subtraction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

section

namespace Euler.PacketWeights

/-- Factorial weight at radius `ρ` for the Gevrey-two energy series. -/
@[expose] noncomputable def weight (ρ : ℝ) (n : ℕ) : ℝ :=
  ρ ^ n / (n.factorial : ℝ) ^ 2

/-- The weights are positive for a positive radius. -/
theorem weight_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : 0 < weight ρ n := by cas

/-- Factorials are nonzero in `ℝ`. -/
theorem factorial_cast_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by positivity

/-- The weight cancels the factorials of the unshifted majorant:
`weight ρ n · majorant R 0 n = (ρR)ⁿ`. -/
theorem weight_majorant_zero (ρ R : ℝ) (n : ℕ) :
    weight ρ n * Euler.Gevrey.majorant R 0 n = (ρ * R) ^ n := by
  unfold weight Euler.Gevrey.majorant
  simp only [Nat.add_zero, mul_pow]
  field_simp [factorial_cast_ne_zero n]

/-- The binomial gain that compensates a Gevrey-2 derivative in a non-top commutator. -/
private theorem choose_add_lower (j l : ℕ) (hl : 1 ≤ l) :
    j + 1 ≤ (j + l).choose l := by
  rw [← Nat.choose_symm_add]
  have h := Nat.choose_le_choose j (Nat.add_le_add_left hl j)
  simpa only [Nat.choose_succ_self_right] using h

/-- The shifted weight ratio after (3.54), written without truncated
natural subtraction. -/
private theorem shifted_source_ratio (ρ : ℝ) (hρ : ρ ≠ 0) (j l : ℕ) :
    ((j + l + 1 : ℕ) : ℝ) * weight ρ (j + l + 1) * ((j + l).choose l : ℝ) /
        (weight ρ l * ((j + 1 : ℕ) : ℝ) * weight ρ (j + 1)) =
      1 / ((j + l + 1).choose l : ℝ) := by
  have hl₀ : l ≤ j + l := Nat.le_add_left l j
  have hl₁ : l ≤ j + l + 1 := hl₀.trans (Nat.le_add_right _ _)
  have hsub : j + l + 1 - l = j + 1 := by omega
  rw [Nat.cast_choose ℝ hl₀, Nat.cast_choose ℝ hl₁]
  simp only [Nat.add_sub_cancel_right, hsub]
  unfold weight
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_add, pow_one]
  field_simp [factorial_cast_ne_zero, hρ]

/-- The external-commutator weight ratio for the commutator terms of (3.49). -/
private theorem external_commutator_ratio (ρ : ℝ) (hρ : ρ ≠ 0) (j l : ℕ) :
    weight ρ (j + l) * ((j + l).choose l : ℝ) /
        (weight ρ l * ((j + 1 : ℕ) : ℝ) * weight ρ (j + 1)) =
      ρ⁻¹ * ((j + 1 : ℕ) : ℝ) / ((j + l).choose l : ℝ) := by
  rw [Nat.cast_choose ℝ (Nat.le_add_left l j)]
  simp only [Nat.add_sub_cancel_right]
  unfold weight
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_add, pow_one]
  field_simp [factorial_cast_ne_zero, hρ]

/-- The shifted weight ratio after (3.54) is at most one, uniformly in the derivative indices. -/
theorem shifted_source_ratio_le_one (ρ : ℝ) (hρ : ρ ≠ 0) (j l : ℕ) :
    ((j + l + 1 : ℕ) : ℝ) * weight ρ (j + l + 1) * ((j + l).choose l : ℝ) /
        (weight ρ l * ((j + 1 : ℕ) : ℝ) * weight ρ (j + 1)) ≤ 1 := by
  rw [shifted_source_ratio ρ hρ j l]
  have hn : 0 < (j + l + 1).choose l :=
    Nat.choose_pos ((Nat.le_add_left l j).trans (Nat.le_add_right _ _))
  have hp : (0 : ℝ) < ((j + l + 1).choose l : ℝ) := by exact_mod_cast hn
  apply (div_le_one hp).2
  exact_mod_cast hn

/-- The non-top ratio in (3.49) is at most the inverse radius, with no order loss. -/
theorem external_commutator_ratio_le (ρ : ℝ) (hρ : 0 < ρ) (j l : ℕ)
    (hl : 1 ≤ l) :
    weight ρ (j + l) * ((j + l).choose l : ℝ) /
        (weight ρ l * ((j + 1 : ℕ) : ℝ) * weight ρ (j + 1)) ≤ ρ⁻¹ := by
  rw [external_commutator_ratio ρ hρ.ne' j l]
  have hp : (0 : ℝ) < ((j + l).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left l j)
  have hb : ((j + 1 : ℕ) : ℝ) ≤ ((j + l).choose l : ℝ) := by
    exact_mod_cast choose_add_lower j l hl
  exact (div_le_iff₀ hp).2 (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hρ.le))

end Euler.PacketWeights

end

end
