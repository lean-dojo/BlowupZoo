/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramAssembly
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactEval
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeRowErrors
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts

/-!
# The compact layout of the residual rows

A compact row placed at the Laurent slots of one parity (`expandRow`) keeps differences
(`expandRow_sub`) and its `ℓ¹` norm over a window it fills (`sum_abs_expandRow`); the `rLen k`
compact slots of the parity `kParity k` fill the window `601` (`rLen_kParity`, `kParity_lt`), and
the nodes of the split are those of the kernel (`betaNode_eq_resBeta`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset ResidualRows FiniteRank FiniteRank.OddCoefficients

/-- `expandRow` of a difference is the difference of the `expandRow`. -/
theorem expandRow_sub (r q : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    expandRow r q f i - expandRow r q g i = expandRow r q (fun t ↦ f t - g t) i := by
  unfold expandRow
  split_ifs <;> ring

/-- The `ℓ¹` norm of a compact row placed on a window it fills is its own `ℓ¹` norm. -/
theorem sum_abs_expandRow {r q T : ℕ} (hr : r < 2) (hT : 2 * T = 2 * (q - 1) + 2 * r)
    (hq : 0 < q) (x : ℕ → ℝ) :
    ∑ i ∈ range (2 * T + 1), |expandRow r q x i| = ∑ t ∈ range q, |x t| := by
  have e : ∀ i, |expandRow r q x i| = expandRow r q (fun t ↦ |x t|) i * 1 := by
    intro i
    unfold expandRow
    split_ifs <;> simp
  rw [sum_congr rfl fun i _ ↦ e i, sum_expandRow hr hT hq]
  simp

/-- The nodes of the split are the nodes of the kernel. -/
theorem betaNode_eq_resBeta (i : ℕ) : betaNode 1806 i = resBeta i := by
  unfold betaNode resBeta; norm_num

/-- The `rLen k` compact slots of the parity `kParity k` fill the window `601`. -/
theorem rLen_kParity (k : ℕ) : 2 * 601 = 2 * (rLen k - 1) + 2 * kParity k := by
  rcases rLen_cases k with h | h <;> rw [h.2] <;> unfold kParity
  · rw [ite_eq_left h.1]
  · rw [ite_eq_right h.1]

/-- The parities of the components are `0` or `1`. -/
theorem kParity_lt (k : ℕ) : kParity k < 2 := by unfold kParity; split_ifs <;> norm_num

end NavierStokes.Nonuniqueness.Determinant
