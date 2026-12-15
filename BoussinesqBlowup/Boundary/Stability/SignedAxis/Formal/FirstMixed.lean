module

public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.PerturbationTransport
public import BoussinesqBlowup.Boundary.Interfaces.Bundle

/-!
# Both completed transport ratios on the first cell

## Motivation
Can the first mixed-derivative height bound the actual signed-axis consumer without a
quotient at a zero mesh coordinate?

## The idea
Each coordinate ray stays in the first cell. One constant gradient bound along it supplies
a stopped candidate. All common lower bounds lie below this candidate, so their supremum
after inserting the raw entry also fits, provided the raw entry fits. The full budget
includes the fixed Poisson price before the height is formed.

## Main results
* `Budgets.fullTransportRatio_le_of_test` (all): cap the completed quotient with a raw
  ceiling and a direct or stopped test.
* `Budgets.axis_margin_of_first_mixed` (all): one common mixed height on both ray interiors
  pays the two transport entries in the signed test for `Budgets.forProfile`.

## Relations
Uses `closedPrice_fullRay`, `RayAverageBound.of_uniform` and `SupWeight.axis_margin_of_cell_price`.

## What stays open
The writer must cover the physical mixed-gradient envelope and the signed first-cell rate.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis.Approximation

/-- A raw ceiling and either one direct or one stopped comparison cap the completed
full entry. No minimizing partition is used. -/
theorem Budgets.fullTransportRatio_le_of_test {D : FiniteRankData} (B : Budgets D)
    (P : FrozenProfile) (axis : Fin 2) {x : ℝ^2} (hx : x ∈ quadrant) {price : ℝ}
    (raw : B.forcingInput.transportRatio axis x ≤ price)
    (test : P.strainBound + B.finiteRankNonlinear.velocity axis x / x axis ≤ price ∨
      RayAverageBound (fun t ↦ P.strainBound + B.gradientForcing.strainFreeGradient 0
        (PDE.coordinateLine axis x t)) (x axis) price) :
    (B.withFullTransport P).forcing.transportRatio axis x ≤ price := by
  classical
  change (if x ∈ quadrant then _ else _) ≤ _
  rw [ite_eq_left hx, ← closedPrice_fullRay]
  rcases test with direct | ray
  · exact closedPrice_le_of_mem raw (Set.mem_insert _ _) direct
  · exact closedPrice_le_of_mem raw (Set.mem_insert_of_mem _ ray) le_rfl

/-- On the first cell one mixed-gradient height bounds both coordinate-ray averages.
The raw height and the physical envelope must both fit; a bound on the velocity alone
would not bound the completed table. The signed remainder must pay the common rate. -/
theorem Budgets.axis_margin_of_first_mixed {D : FiniteRankData} (B : Budgets D)
    (P : FrozenProfile) (br : ResidualBudget) (rate : ℝ) {x : ℝ^2} (hx : x ∈ quadrant)
    {energy mixed strain other damping : ℝ} (he : 0 ≤ energy) (hm : 0 ≤ mixed + strain)
    (raw : ∀ idx, B.forcingInput.transportRatio idx x ≤ energy * (mixed + strain))
    (heights : ∀ idx, ∀ t ∈ Set.Ioo 0 (x idx), let y := PDE.coordinateLine idx x t
      B.forcingInput.strainFreeGradient 0 y ≤ energy * mixed ∧
      B.nonlinearTables.velocityEnvelope B.velocity B.poissonError
        ((B.withFrozenPoisson P).forcingInput.withPhysicalRemainder D.approx)
        (gradientComponent 0) y ≤ energy * mixed)
    (hstrain : P.strainBound ≤ energy * strain)
    (hother : let bf := (B.forProfile P).forcing
      (P.axisLinearBound bf energyThreshold x + br.axis x + axisWeight x / decayWeight 0 x *
        (bf.finiteRankNonlinear 0 x + bf.residualOperator 0 x)) * (√2 / holderCoupling) /
          energyThreshold ≤ other)
    (hd : P.dampingCoefficient 0 axisWeight x ≤ damping)
    (paid : rate ≤ -damping - other - energy * ((5 / 2) * mixed + (7 / 2) * strain)) :
    SupWeight.axis.margin P br (B.forProfile P).forcing rate x := by
  apply SupWeight.axis_margin_of_cell_price P br _ rate x (fun _ ↦ mixed + strain) he
    (hstrain := hstrain) (hother := hother) (hd := hd)
  · intro idx
    apply (B.withFrozenPoisson P).fullTransportRatio_le_of_test P idx hx (raw idx)
    right
    have pos : 0 < x idx := by fin_cases idx <;> first | exact hx.1 | exact hx.2
    apply RayAverageBound.of_uniform pos
    intro t ht
    have hq := coordinateLine_mem_quadrant idx hx ht.1
    obtain ⟨hr, hp⟩ := heights idx t ht
    rw [mul_add, add_comm (energy * mixed)]
    apply add_le_add hstrain
    simp only [Budgets.gradientForcing, NonlinearTableBudget.withGradientFloor,
      NonlinearTableBudget.pointFloor, ite_eq_left hq, max_le_iff]
    exact ⟨hr, hp⟩
  · exact weightTransportBound_axis_le_global (show 0 < x 0 from hx.1).ne' _ (fun _ ↦ hm)
  · simpa only [max_self] using (by linarith only [paid] :
      rate ≤ -damping - other - energy * (strain + ((mixed + strain) / 2 + 2 * (mixed + strain))))

end Boussinesq.BoundaryBlowup
