/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.ModeBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeConstBounds

/-!
# The node constants of the even kernel against their real values

The even kernel reads the node constants `n < 13` of the residual kernel, rounded from the same
stored sine and cosine of the node, and the constant `13`, the coefficient `-cos β / 22²` of the
angular Laplacian on the quotient rows. Every constant `n < 14` is within `evNcErr n` of `2^48`
times its real value `evNodeConstReal n β` at the node `β_j`, `j ≤ 1806`
(`abs_evNodeConst_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Determinant.ResidualKernel (rDiv)

/-- The real node constants of the even kernel: those of the residual kernel and `13`
`-cos β / 22²`. -/
def evNodeConstReal (n : ℕ) (β : ℝ) : ℝ := if n = 13 then -(Real.cos β / 484) else resNodeConst n β

/-- The error bounds of the node constants at `2^48`. -/
def evNcErr (n : ℕ) : ℝ := if n = 13 then 1 / 2 + 1 / 2 ^ 20 else ncErr n

/-- The even and odd residual kernels use the same node angle `j*π/3612`. -/
theorem evBeta_eq_resBeta (j : ℕ) : evBeta j = resBeta j := rfl

/-- The even kernel reads the same stored node cosine word as the odd residual kernel. -/
theorem evenKernel_nodeCos (j : ℕ) : evenKernel.nodeCos j = residualKernel.nodeCos j := rfl

/-- The even kernel reads the same stored node sine word as the odd residual kernel. -/
theorem evenKernel_nodeSin (j : ℕ) : evenKernel.nodeSin j = residualKernel.nodeSin j := rfl

/-- The generic node-constant computation agrees for the even and odd kernel records because their
node sine and cosine words agree. -/
theorem evenKernel_nodeConst (j n : ℕ) :
    evenKernel.nodeConst j n = residualKernel.nodeConst j n := by
  unfold ResidualKernel.nodeConst
  rw [evenKernel_nodeCos, evenKernel_nodeSin]

/-- Apart from the extra even angular-Laplacian constant 13, the even node constants are exactly
those of the odd residual kernel. -/
theorem evNodeConst_of_ne {j n : ℕ} (hn : n ≠ 13) :
    evNodeConst evenKernel j n = residualKernel.nodeConst j n := by
  have hb : Nat.beq n 13 = false := by
    cases h : Nat.beq n 13
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hn
  unfold evNodeConst
  rw [hb, Bool.cond_false, evenKernel_nodeConst]

/-- Even constant 13 is the nearest-integer division of the negated stored cosine word by
`484*2^14`, representing `-cos β / 22²` at scale `2^48`. -/
theorem evNodeConst_thirteen (j : ℕ) :
    evNodeConst evenKernel j 13 = rDiv (-(residualKernel.nodeCos j)) (484 * 2 ^ 14) := by
  unfold evNodeConst
  rw [show Nat.beq 13 13 = true from rfl, Bool.cond_true, evenKernel_nodeCos]

/-- **The node constants of the even kernel.** -/
theorem abs_evNodeConst_sub_le {j n : ℕ} (hj : j ≤ 1806) (hn : n < 14) :
    |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * evNodeConstReal n (evBeta j)| ≤ evNcErr n := by
  by_cases h13 : n = 13
  · subst h13
    rw [evNodeConst_thirteen]
    unfold evNodeConstReal evNcErr
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hw := (nodeWords_resBeta j).cos
    have hq := abs_rDiv_sub_le (-(residualKernel.nodeCos j)) (den := 484 * 2 ^ 14) (by norm_num)
    set C := residualKernel.nodeCos j
    set c := Real.cos (resBeta j)
    rw [evBeta_eq_resBeta]
    have e : ((-C : ℤ) : ℝ) / ((484 * 2 ^ 14 : ℕ) : ℝ) - 2 ^ 48 * -(c / 484) =
        -((C : ℝ) - 2 ^ 62 * c) / (484 * 2 ^ 14) := by push_cast; ring
    have he : |((-C : ℤ) : ℝ) / ((484 * 2 ^ 14 : ℕ) : ℝ) - 2 ^ 48 * -(c / 484)| ≤ 1 / 2 ^ 20 := by
      rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 484 * 2 ^ 14),
        div_le_iff₀ (by positivity)]
      calc |(C : ℝ) - 2 ^ 62 * c| ≤ 1 := hw
        _ ≤ 1 / 2 ^ 20 * (484 * 2 ^ 14) := by norm_num
    calc |(rDiv (-C) (484 * 2 ^ 14) : ℝ) - 2 ^ 48 * -(c / 484)|
        ≤ |(rDiv (-C) (484 * 2 ^ 14) : ℝ) - ((-C : ℤ) : ℝ) / ((484 * 2 ^ 14 : ℕ) : ℝ)| +
          |((-C : ℤ) : ℝ) / ((484 * 2 ^ 14 : ℕ) : ℝ) - 2 ^ 48 * -(c / 484)| := abs_sub_le _ _ _
      _ ≤ 1 / 2 + 1 / 2 ^ 20 := add_le_add hq he
  · rw [evNodeConst_of_ne h13]
    unfold evNodeConstReal evNcErr
    rw [ite_eq_right h13, ite_eq_right h13, evBeta_eq_resBeta]
    exact abs_nodeConst_sub_le hj (by omega)

end NavierStokes.Nonuniqueness.EvenResidual
