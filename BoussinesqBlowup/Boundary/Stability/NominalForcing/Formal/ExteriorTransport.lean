module

public import BoussinesqBlowup.Boundary.Stability.NonlinearDecomposition
public import BoussinesqBlowup.Boundary.FiniteRank.Regularity
import Mathlib.Tactic

/-!
# Where velocity heights enter the finite-rank product

## Motivation
Does a change in the two velocity heights affect every term of the modified forcing?

## The idea
Subtract at the same observation. The common strain, its jet correction and all stretching
terms cancel. Outside the mode box the remaining within-derivatives vanish locally.

## Main results
* `jetCorrectedVelocityTerm_sub_of_same_gradient` (all): the two transport differences remain.
* `FiniteRankData.partialDerivWithin_duhamelSum_eq_zero_of_outside` (family): both range
  derivatives vanish outside the box on the closed upper half-plane.

## Relations
Uses `FiniteRankData.duhamelSum_component_eq_zero` and `jetCorrectedVelocityTerm`.

## What stays open
Whether these support conditions or other cell prices hide the archived lower-radius candidate.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE Set Filter
open scoped Topology

/-- At fixed strain and gradient, only the two transport products change at the observation. -/
theorem jetCorrectedVelocityTerm_sub_of_same_gradient
    (left right : VelocityComponent → ℝ^2 → ℝ) (strain : ℝ) (range : PerturbationState)
    (point : ℝ^2) (component : Fin 3) (hxx : left .ux point = right .ux point)
    (hxy : left .uy point = right .uy point) (hyx : left .vx point = right .vx point) :
    (jetCorrectedVelocityTerm left strain range).component component point -
        (jetCorrectedVelocityTerm right strain range).component component point =
      -(left .u point - right .u point) * partialDerivWithin 0 (range.component component)
        {y | 0 ≤ y 1} point - (left .v point - right .v point) *
          partialDerivWithin 1 (range.component component) {y | 0 ≤ y 1} point := by
  simp only [jetCorrectedVelocityTerm, PerturbationState.sub_component, Pi.sub_apply]
  fin_cases component <;> simp [PerturbationState.component, velocityTerm, transportTerm,
    hxx, hxy, hyx] <;> ring

/-- Both within-derivatives vanish strictly outside the support box, including on the wall. -/
theorem FiniteRankData.partialDerivWithin_duhamelSum_eq_zero_of_outside {D : FiniteRankData}
    {a : D.Mode → ℝ → ℝ} {bound t : ℝ} (ht : 0 ≤ t)
    (modes : ∀ m s j (y : ℝ^2), 0 ≤ s → 0 ≤ y 1 → (bound < |y 0| ∨ bound < y 1) →
      (D.solution m s).component j y = 0) (dir : Fin 2) (j : Fin 3) {p : ℝ^2}
    (hp : 0 ≤ p 1) (out : bound < |p 0| ∨ bound < p 1) :
    partialDerivWithin dir ((D.duhamelSum a t).component j) {y | 0 ≤ y 1} p = 0 := by
  have h₀ : Continuous fun y : ℝ^2 ↦ y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h₁ : Continuous fun y : ℝ^2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have exterior : IsOpen {y : ℝ^2 | bound < |y 0| ∨ bound < y 1} :=
    (isOpen_lt continuous_const h₀.abs).union (isOpen_lt continuous_const h₁)
  have vanish : (D.duhamelSum a t).component j =ᶠ[𝓝[{y | 0 ≤ y 1}] p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (exterior.mem_nhds out)]
      with y hy hout
    exact D.duhamelSum_component_eq_zero modes ht j hy hout
  simp [partialDerivWithin, vanish.fderivWithin_eq_of_mem (𝕜 := ℝ) hp]

end Boussinesq.BoundaryBlowup
