/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.GramTableRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberAmplitude
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.GramBudget
public import NavierStokes.Nonuniqueness.Exact.Candidates.FiniteRankBounds

/-!
# The Gram entries of the fields `q_j^U` of (4.84) from the node family of the even sector

## Motivation

The bound (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) bounds the largest
eigenvalue of the Gram matrix of the fields `q_j = Q ψ̄_j / λ̄_j`, for the `18` retained even
eigenfunctions of the November data. The node family of the even sector has, for each pair
`a ≤ b`, the sums over the `1280` nodes of the radial rule of the two slots of the pair. How far
is the entry `∫ ⟪q_a, q_b⟫` from the number read from these sums?

## The idea

The retained eigenfunction `ψ̄_a` is almost everywhere on the ball the combination of the Bessel
fields of the even modes with the stored coordinates, and
`∫ ⟪q_a, q_b⟫ = (λ̄_a λ̄_b)⁻¹ ∫_Ω ⟪Q ψ̄_a, Q ψ̄_b⟫`. The November `Q` has budgets for the rule with
`40` panels, with remainder constant `2 ^ (-63)`. At a node whose flag is `1` the kernel with
zero tables gives the value of the pair within the Cauchy-Schwarz error of the node, for the
frames of the rows, and these frames are the frames of the combinations. The amplitude of each
combination is at most `4500`. So the theorem of `Forcing/GramTableRule.lean` applies to every
pair, and the error is a function of the two diagonal numbers of the pair.

## Main results

All for one example, the November data, for all pairs `a ≤ b` of the `18` retained even
eigenfunctions, and for flags `1` at all nodes as a hypothesis.

* `evenQValue a b`: the number `R / 2 ^ 168 + (π / 2) P / 2 ^ 176` read from the sums `R`, `P`
  of the two slots of the pair over the nodes.
* `abs_integral_ball_evenQ_sub_le`: `∫_Ω ⟪Q ψ̄_a, Q ψ̄_b⟫` is within
  `tabGramError evenQRE evenQRho (evenQValue a a) (evenQValue b b) + 2π · 4500² / 2 ^ 63` of
  `evenQValue a b`.
* `abs_integral_inner_qEven_sub_le`: `∫ ⟪q_a, q_b⟫` is within `|(λ̄_a λ̄_b)⁻¹|` times this error
  of `(λ̄_a λ̄_b)⁻¹ evenQValue a b`.

## Relations

The general theorem is `GramBudgets.abs_integral_ball_sub_tabGramValue_le`
(`Forcing/GramTableRule.lean`), with `tabGramValue` and `tabGramError`. The budgets are
`gramBudgets_compensation` (`ExactCert/Forcing/GramBudget.lean`), the statement of the kernel at
a node is `evenQ_node_cs` with `evenQRE`, `evenQRho` (`Forcing/EvenQNode.lean`), the outputs are
`evenQOut` (`Forcing/EvenQPrograms.lean`). `evenPsiFun_eq`, `evenPsi_combinationFrame_eq`,
`evenPsi_gramAmplitude_le` and `evenMode_rate_add_le` are of `Forcing/NovemberAmplitude.lean`,
`psiEven_ae` of `Forcing/NovemberFieldRows.lean`, `integral_inner_qEven_eq` of
`Candidates/FiniteRankBounds.lean`. The modes, the roots and `basisParameters_evenRoot` are
level 8's. The flags are `evenQFlags` and the sums are the slots of the total
(`ExactCert/EvenQGram/Total.lean`, `Forcing/RuleTotals.lean`). `Forcing/EvenQBound.lean` takes
the enclosure of the entries as a hypothesis.

## What stays open

* The flags of the nodes are a hypothesis here.
* `evenQValue` has the part that multiplies `π / 2`. The rational entries of
  `Forcing/EvenQBound.lean` read the first slot only, so the sums of the second slots have to be
  `0` or bounded (`tabGramValue_eq_of_pi_sum_eq_zero`).
* The statements are for `a ≤ b`. The other pairs follow from the symmetry of the Gram matrix.
* The error is not evaluated here: `tabGramError_mono` and `tabGramError_le_of_sq_le` reduce it
  to bounds of `evenQRE`, `evenQRho` and of the diagonal numbers.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 4.5.1, p. 43.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The value of the pair `(a, b)` of the fields `Q ψ̄_j` of the even sector**, read from the
node family: `R / 2 ^ 168 + (π / 2) P / 2 ^ 176`, where `R` and `P` are the sums over the `1280`
nodes of the two slots of the pair in `evenQOut p i` with the integer node weights. -/
def evenQValue (a b : ℕ) : ℝ := tabGramValue 18 evenQOut a b

/-- The value of a pair in the sums of its two slots. -/
theorem evenQValue_eq (a b : ℕ) :
    evenQValue a b = ((tabPairSum evenQOut (2 * pairIdx 18 a b) : ℤ) : ℝ) / 2 ^ 168 +
      π / 2 * ((tabPairSum evenQOut (2 * pairIdx 18 a b + 1) : ℤ) : ℝ) / 2 ^ 176 := by
  unfold evenQValue tabGramValue
  rfl

/-- **The Gram entries of the fields `Q ψ̄_j` of the even sector.** If the flag of the kernel is
`1` at all `1280` nodes of the rule with `40` panels, then for `a ≤ b` the integral
`∫_{B(0,32)} ⟪Q ψ̄_a, Q ψ̄_b⟫` of the smooth functions of the retained even eigenfunctions is
within `tabGramError evenQRE evenQRho G_aa G_bb + 2π · 4500² / 2 ^ 63` of `G_ab`, with
`G = evenQValue`. The first term has the errors of the nodes and of the integer weights, the
second is the remainder of the rule for amplitudes at most `4500`. -/
theorem abs_integral_ball_evenQ_sub_le
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut p i) = 1)
    {a b : Fin 18} (hab : a ≤ b) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32, ⟪Q x (evenPsiFun a x), Q x (evenPsiFun b x)⟫) -
        evenQValue a b| ≤
      tabGramError evenQRE evenQRho (evenQValue a a) (evenQValue b b) +
        2 * π * (4500 * 4500 / 2 ^ 63) := by
  have h := gramBudgets_compensation.abs_integral_ball_sub_tabGramValue_le
    (k := fun k : Fin 1257 ↦ (evenMode k).kind) (l := fun k ↦ (evenMode k).degree)
    (α := evenRoot) basisParameters_evenRoot (fun k ↦ evenCoeff k a)
    (k' := fun k : Fin 1257 ↦ (evenMode k).kind) (l' := fun k ↦ (evenMode k).degree)
    (α' := evenRoot) basisParameters_evenRoot (fun k ↦ evenCoeff k b)
    evenMode_rate_add_le 18 evenQOut a b evenQRE_nonneg evenQRho_nonneg
    (fun p hp i ↦ by
      rw [evenPsi_combinationFrame_eq a, evenPsi_combinationFrame_eq b]
      exact (evenQ_node_cs hp i (hflags p hp i i.isLt) hab).1)
    (fun p hp i ↦ (evenQ_node_cs hp i (hflags p hp i i.isLt) hab).2.1)
    (fun p hp i ↦ (evenQ_node_cs hp i (hflags p hp i i.isLt) hab).2.2)
  simp only [evenQValue, Q, evenPsiFun_eq]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (mul_le_mul (evenPsi_gramAmplitude_le a)
    (evenPsi_gramAmplitude_le b) (gramAmplitude_nonneg _ _ _ _) (by norm_num)) (by positivity)

/-- **The Gram entries of the fields `q_j^U` of (4.84).** If the flag of the kernel is `1` at
all `1280` nodes, then for `a ≤ b` the entry `∫ ⟪q_a, q_b⟫` of the Gram matrix of the fields
`q_j = Q ψ̄_j / λ̄_j` is within `|(λ̄_a λ̄_b)⁻¹|` times the error of
`abs_integral_ball_evenQ_sub_le` of `(λ̄_a λ̄_b)⁻¹ evenQValue a b`. -/
theorem abs_integral_inner_qEven_sub_le
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut p i) = 1)
    {a b : Fin 18} (hab : a ≤ b) :
    |(∫ x, ⟪qEven a x, qEven b x⟫) -
        (evenEigenTable.eigenvalue a)⁻¹ * (evenEigenTable.eigenvalue b)⁻¹ * evenQValue a b| ≤
      |(evenEigenTable.eigenvalue a)⁻¹ * (evenEigenTable.eigenvalue b)⁻¹| *
        (tabGramError evenQRE evenQRho (evenQValue a a) (evenQValue b b) +
          2 * π * (4500 * 4500 / 2 ^ 63)) := by
  rw [integral_inner_qEven_eq a b (psiEven_ae a) (psiEven_ae b), ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_ball_evenQ_sub_le hflags hab) (abs_nonneg _)

end NavierStokes.Nonuniqueness.Exact.November
