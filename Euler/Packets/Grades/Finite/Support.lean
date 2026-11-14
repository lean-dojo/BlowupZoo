/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Grades.Finite.Algebra

/-!
# Degree bounds and the shift from a fast derivative

Coefficients vanishing above `M` can be evaluated at any larger degree without change, and
truncation at `M` does not change the degree-`M` sum. A fast derivative carries a factor `κ⁻¹`; when
the constant grade vanishes, `κ⁻¹ ∑ κⁿuₙ` is the sum of the shifted coefficients `shiftDown M u`.

## Main definitions

* `shiftDown`: the coefficients truncated at `M` and shifted down one grade: grade `n` is `u_{n+1}`
  for `n < M`

## Main results

* `evaluate_extend`: if `uₙ = 0` above `M`, the degree-`N` sum equals the degree-`M` sum for `N ≥ M`
* `evaluate_truncate`: truncation at `M` does not change the degree-`M` sum
* `evaluate_truncate_extend`: the truncation at `M` has the same sum at every degree `N ≥ M`
* `shiftDown_above`: the shifted coefficients vanish from grade `M` on
* `inverse_evaluate_shiftDown`: if `u₀ = 0`, then `κ⁻¹ ∑_{n ≤ M} κⁿuₙ` is the sum of `shiftDown M u`
* `inverse_evaluate_shiftDown_extend`: the same identity with the shifted sum evaluated at any
  degree `N ≥ M`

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

omit [Module ℝ V] in
/-- The truncation at `M` keeps `uₙ` for `n ≤ M`. -/
@[simp] theorem truncate_of_le (M n : ℕ) (u : ℕ → V) (hn : n ≤ M) :
    truncate M u n = u n := ite_eq_left hn

omit [Module ℝ V] in
/-- The truncation at `M` is zero above `M`. -/
@[simp] theorem truncate_of_gt (M n : ℕ) (u : ℕ → V) (hn : M < n) :
    truncate M u n = 0 := ite_eq_right (not_le.mpr hn)

/-- If `uₙ = 0` above `M`, the degree-`N` sum equals the degree-`M` sum for `N ≥ M`. -/
private theorem evaluate_extend (M N : ℕ) (hMN : M ≤ N) (κ : ℝ) (u : ℕ → V)
    (hu : ∀ n, M < n → u n = 0) : evaluate N κ u = evaluate M κ u := by
  have hz : ∑ n ∈ Ico (M+1) (N+1), κ^n • u n = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [hu n (by have h := (mem_Ico.mp hn).1; omega), smul_zero]
  have h := sum_range_add_sum_Ico (fun n ↦ κ^n • u n) (Nat.add_le_add_right hMN 1)
  rw [hz, add_zero] at h
  exact h.symm

/-- Truncation at `M` does not change the degree-`M` sum. -/
private theorem evaluate_truncate (M : ℕ) (κ : ℝ) (u : ℕ → V) :
    evaluate M κ (truncate M u) = evaluate M κ u := by
  apply sum_congr rfl
  intro n hn
  rw [truncate_of_le M n u (by have h := mem_range.mp hn; omega)]

/-- The truncation at `M` has the same sum at every degree `N ≥ M`. -/
theorem evaluate_truncate_extend (M N : ℕ) (hMN : M ≤ N) (κ : ℝ) (u : ℕ → V) :
    evaluate N κ (truncate M u) = evaluate M κ u :=
  (evaluate_extend M N hMN κ (truncate M u) (fun n hn ↦ truncate_of_gt M n u hn)).trans
    (evaluate_truncate M κ u)

/-- The coefficients truncated at `M` and shifted down one grade: grade `n` is `u_{n+1}` for
`n < M`. -/
@[expose] def shiftDown (M : ℕ) (u : ℕ → V) (n : ℕ) : V := truncate M u (n+1)

omit [Module ℝ V] in
/-- The shifted coefficients vanish from grade `M` on. -/
theorem shiftDown_above (M n : ℕ) (u : ℕ → V) (hn : M ≤ n) : shiftDown M u n = 0 :=
  truncate_of_gt M (n+1) u (by omega)

/-- If `u₀ = 0`, then `κ⁻¹ ∑_{n ≤ M} κⁿuₙ` is the sum of `shiftDown M u`. -/
theorem inverse_evaluate_shiftDown (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (u : ℕ → V) (hu : u 0 = 0) :
    κ⁻¹ • evaluate M κ u = evaluate M κ (shiftDown M u) := by
  rw [inverse_evaluate M κ hκ u hu, evaluate, sum_range_succ]
  rw [shiftDown_above M M u le_rfl, smul_zero, add_zero]
  apply sum_congr rfl
  intro n hn
  rw [shiftDown, truncate_of_le M (n+1) u (by have h := mem_range.mp hn; omega)]

/-- The same identity with the shifted sum evaluated at any degree `N ≥ M`. -/
theorem inverse_evaluate_shiftDown_extend (M N : ℕ) (hMN : M ≤ N)
    (κ : ℝ) (hκ : κ ≠ 0) (u : ℕ → V) (hu : u 0 = 0) :
    κ⁻¹ • evaluate M κ u = evaluate N κ (shiftDown M u) :=
  (inverse_evaluate_shiftDown M κ hκ u hu).trans
    (evaluate_extend M N hMN κ (shiftDown M u) (fun n hn ↦ shiftDown_above M n u hn.le)).symm

end Euler.FiniteGrades
