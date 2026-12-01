/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualStageMagnitudes
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeConstBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeYBounds

/-!
# The exact profile data at the nodes

At every node `j ≤ 1806` the exact profile first stage `2^4 resProfStage` at the scale `2^194`
(`rgHA`) is within its error bound (`rgδA`, `rg_hHA`), and the exact node constants (`rgκ`) are
within theirs (`rg_hκ`): the profile hypotheses of the row error bounds of a family
(`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramNodeRows`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset ResidualRows

/-- The exact profile first stage at the node `j`, at the scale `2^194`. -/
abbrev rgHA (j : ℕ) : ℕ → ℕ → ℝ := fun v l ↦ 2 ^ 4 * resProfStage v l (resBeta j)

/-- Its error bound. -/
abbrev rgδA : ℕ → ℕ → ℝ := fun v l ↦ (profStageNum v l : ℝ)

/-- The exact node constants at the node `j`. -/
abbrev rgκ (j : ℕ) : ℕ → ℝ := fun n ↦ resNodeConst n (resBeta j)

/-- The profile stage of the kernel at the node `j` is within `profStageNum` of `2^194` times the
exact profile first stage. -/
theorem rg_hHA (j : ℕ) : ∀ v < 6, ∀ l < 150,
    |(residualKernel.pstageVal (pstAt j) v l : ℝ) - 2 ^ 194 * rgHA j v l| ≤ rgδA v l := by
  intro v hv l hl
  have h := abs_pstageVal_sub_le_num j hv hl
  rw [show (2 : ℝ) ^ 194 * (2 ^ 4 * resProfStage v l (resBeta j)) =
    2 ^ 198 * resProfStage v l (resBeta j) by ring]
  exact h

/-- The node constants of the kernel at the node `j` are within `ncErr` of `2^48` times the exact
node constants. -/
theorem rg_hκ {j : ℕ} (hj : j ≤ 1806) : ∀ n < 13,
    |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * rgκ j n| ≤ ncErr n :=
  fun _ hn ↦ abs_nodeConst_sub_le hj hn

end NavierStokes.Nonuniqueness.Determinant
