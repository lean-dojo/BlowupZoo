module

public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.Reweighted
public import BoussinesqBlowup.Boundary.FiniteRank.NearField
import Mathlib.Tactic

/-!
# The vertical product for an actual finite-rank history

## Motivation
Why can the stopped mixed derivative price be used even for the even component of the range?

## The idea
At fixed time the range is a finite sum of smooth spatial states. Every mode vanishes on the
axis, including the even component by its boundary condition. Integrating preserves that trace.

## Main results
* `abs_duhamelSum_vertical_transport_le` (family): take the lesser of the raw and stopped
  prices at the same point of the same assembled history.

## Relations
Uses `duhamelSum_component_eq_zero_of_forall` and `abs_vertical_transport_le_min`.

## What stays open
Enclosing the two velocity heights and the mixed derivative on the authors' mesh.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Analysis.Approximation Set

/-- At a physical observation, both transport prices apply to the actual Duhamel sum.
The third component has a boundary condition on the axis even though it is not odd. -/
theorem abs_duhamelSum_vertical_transport_le {P : FrozenProfile} {D : FiniteRankData}
    {damping : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D damping b)
    (R : D.SeparatedSolution) (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) {p : ℝ^2} (hp : p ∈ quadrant) {v weight weightCap aux raw slope cap ratio avg : ℝ}
    {cost : ℝ → ℝ} (hw : 0 ≤ weight) (hW : weight ≤ weightCap) (ha : 0 < aux)
    (velocity : |v| ≤ raw) (weighted : |v| * aux ≤ cap) (conversion : p 0 * weight / aux ≤ ratio)
    (stopped : RayAverageBound cost (p 0) avg) :
    let field := (D.duhamelSum a t).component j
    let vert := partialDerivWithin 1 field {y | 0 ≤ y 1}
    |vert p| ≤ slope →
    (∀ s, 0 < s → |partialDerivWithin 0 vert {y | 0 ≤ y 1} (coordinateLine 0 p s)| ≤ cost s) →
    |v * vert p| * weight ≤ min (raw * slope * weightCap) (cap * (ratio * avg)) := by
  intro field vert derivative mixed
  have regular : ContDiff ℝ 3 field := by
    dsimp only [field]
    rw [R.duhamelSum_component_eq ht hc j]
    exact R.contDiff_remainderField hfield a t j
  apply abs_vertical_transport_le_min hp (regular.of_le (by norm_num)).contDiffOn
    (fun y hy hz ↦ FiniteRankData.duhamelSum_component_eq_zero_of_forall ht j fun m τ hτ ↦
      hb.solution_component_eq_zero_of_axis m j hτ hy hz.le) hw ha _ weighted conversion
    stopped mixed
  rw [abs_mul]
  exact mul_le_mul (mul_le_mul velocity derivative (abs_nonneg _) ((abs_nonneg _).trans velocity))
    hW hw (mul_nonneg ((abs_nonneg _).trans velocity) ((abs_nonneg _).trans derivative))

end Boussinesq.BoundaryBlowup
