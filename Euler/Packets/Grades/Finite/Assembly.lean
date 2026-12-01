/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public import Euler.Packets.Grades.Finite.Support

/-!
# Assembling primary and corrector grades

A packet built from primary coefficients `u` and corrector coefficients `c` of degree `M` is the sum
`∑ κⁿuₙ + κ ∑ κⁿcₙ`. `assemble M u c` records its grades as one sequence of degree `M+1`: grade `n`
is `uₙ + c_{n−1}` in the interior, and the top grade is `c_M`. With `u₀ = c₀ = 0`, the sum starts at
`κ¹`.

## Main definitions

* `shiftUp`: the coefficients `u` truncated at `M` and shifted up one grade
* `assemble`: the grades `truncate M u n + shiftUp M c n` of the primary plus corrector packet

## Main results

* `evaluate_shiftUp`: shifting up one grade multiplies the sum by `κ`
* `evaluate_assemble`: the assembled sum is `∑ κⁿuₙ + κ ∑ κⁿcₙ`
* `assemble_interior`: for `1 ≤ n ≤ M`, the assembled grade `n` is `uₙ + c_{n−1}`
* `assemble_last`: the top assembled grade `M+1` is `c_M`
* `assemble_above`: assembled grades above `M+1` vanish

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
-/

public section

noncomputable section

namespace Euler.FiniteGrades

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The coefficients `u` truncated at `M` and shifted up one grade. -/
@[expose] def shiftUp (M : ℕ) (u : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => truncate M u n

/-- The grades `truncate M u n + shiftUp M c n` of the primary plus corrector packet. -/
@[expose] def assemble (M : ℕ) (u c : ℕ → V) (n : ℕ) : V :=
  truncate M u n + shiftUp M c n

/-- Shifting up one grade multiplies the sum by `κ`. -/
private theorem evaluate_shiftUp (M : ℕ) (κ : ℝ) (u : ℕ → V) :
    evaluate (M+1) κ (shiftUp M u) = κ • evaluate M κ u := by
  unfold evaluate
  rw [sum_range_succ']
  simp only [shiftUp, smul_zero, add_zero, smul_sum, smul_smul]
  apply sum_congr rfl
  intro i hi
  rw [truncate_of_le M i u (by have h := mem_range.mp hi; omega), pow_succ']

/-- The assembled sum is `∑ κⁿuₙ + κ ∑ κⁿcₙ`. -/
theorem evaluate_assemble (M : ℕ) (κ : ℝ) (u c : ℕ → V) :
    evaluate (M+1) κ (assemble M u c) = evaluate M κ u + κ • evaluate M κ c := by
  change evaluate (M+1) κ (fun n ↦ truncate M u n+shiftUp M c n) = _
  rw [evaluate_add, evaluate_shiftUp, evaluate_truncate_extend M (M+1) (by omega)]

/-- If `u₀ = 0`, the sum starts at `κ¹`. -/
private theorem evaluate_from_one (M : ℕ) (κ : ℝ) (u : ℕ → V) (hu : u 0 = 0) :
    evaluate M κ u = ∑ i ∈ range M, κ^(i+1) • u (i+1) := by
  unfold evaluate
  rw [sum_range_succ']
  simp only [hu, smul_zero, add_zero]

/-- If `u₀ = c₀ = 0`, the assembled sum is `∑_{i<M} (κ^{i+1}u_{i+1} + κ^{i+2}c_{i+1})`, keeping
the last corrector. -/
theorem evaluate_assemble_from_one (M : ℕ) (κ : ℝ) (u c : ℕ → V)
    (hu : u 0 = 0) (hc : c 0 = 0) :
    evaluate (M+1) κ (assemble M u c) =
      ∑ i ∈ range M, (κ^(i+1) • u (i+1) + κ^(i+2) • c (i+1)) := by
  rw [evaluate_assemble, evaluate_from_one M κ u hu, evaluate_from_one M κ c hc,
    smul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul, show i+2=(i+1)+1 by omega, pow_succ']

omit [Module ℝ V] in
/-- If `u₀ = 0`, the constant assembled grade vanishes. -/
theorem assemble_zero (M : ℕ) (u c : ℕ → V) (hu : u 0 = 0) :
    assemble M u c 0 = 0 := by
  simp [assemble, shiftUp, hu]

omit [Module ℝ V] in
/-- For `1 ≤ n ≤ M`, the assembled grade `n` is `uₙ + c_{n−1}`. -/
theorem assemble_interior (M n : ℕ) (hn : 1 ≤ n) (hMn : n ≤ M) (u c : ℕ → V) :
    assemble M u c n = u n+c (n-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, assemble, shiftUp, truncate_of_le M (j+1) u hMn,
    truncate_of_le M j c (by omega), Nat.add_sub_cancel]

omit [Module ℝ V] in
/-- The top assembled grade `M+1` is `c_M`. -/
theorem assemble_last (M : ℕ) (u c : ℕ → V) :
    assemble M u c (M+1) = c M := by
  simp only [assemble, shiftUp, truncate_of_gt M (M+1) u (by omega),
    truncate_of_le M M c le_rfl, zero_add]

omit [Module ℝ V] in
/-- Assembled grades above `M+1` vanish. -/
theorem assemble_above (M n : ℕ) (hn : M + 1 < n) (u c : ℕ → V) :
    assemble M u c n = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [assemble, shiftUp, truncate_of_gt M (j+1) u (by omega),
    truncate_of_gt M j c (by omega), add_zero]

end Euler.FiniteGrades
