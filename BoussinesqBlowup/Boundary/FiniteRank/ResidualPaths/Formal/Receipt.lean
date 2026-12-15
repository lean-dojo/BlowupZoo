module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.ObservedPrice
import BoussinesqBlowup.Boundary.Analysis.StrainBound
import BoussinesqBlowup.Boundary.FiniteRank.CoefficientBounds

/-!
# The one-site and common-edge residual checks

## Motivation
Which integral would a numerical receipt have to enclose to cover all stopped histories?

## The idea
Use a singleton observation for decay and a signed two-site observation for the edge. Replace
the physical response by the numerical brackets minus their common assembled Poisson action.

## Main results
* `Budgets.residual_point_test_iff_mass` (family): exact one-site price.
* `Budgets.residual_edge_test_iff_mass` (family): exact price at the stated ordered pair.

* `Budgets.forStoppedProfile_eq_of_certificates` (all): every old budget is recovered.
* `Certificates.ofProfile` (all): the two physical prices supply the internal tests.

## Relations
Uses `SpaceTimeSpec.residual_samples_test_iff` and `Budgets.testsResidualEdge_iff_numerical`.
Both outlines use the factory.

## What stays open
Neither equivalence proves the archived cell enclosures of these signed densities.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set

/-- The numerical-bracket point test charges exactly the total mass of the corrected physical
density at the very same site, times its decay weight. -/
theorem Budgets.residual_point_test_iff_mass {P : FrozenProfile} {D : FiniteRankData}
    (B : Budgets D) (hP : P.Spec) (sep : D.HasSeparatedModes) (loc : LocalEvolutionSpec P D)
    (hs : SpaceTimeSpec P D B.spaceTime) (weak : D.HasWeakEvolution P)
    (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0) (hn : ∀ m, 0 ≤ B.spaceTime.coefficient m)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) (cap : ℝ) :
    (∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ B.spaceTime.coefficient m * energyThreshold) →
      |(D.tabulatedResidual P a t).component j x| * decayWeight j x ≤ cap) ↔
    decayWeight j x * D.residualObservationMass P (fun m ↦ B.spaceTime.coefficient m *
      energyThreshold) (fun W ↦ W.component j x) ≤ cap := by
  obtain ⟨rep, reg, -, -, stream, regular, numerical⟩ := sep.exists_numericalSeparated
  have price := hs.residual_samples_test_iff hP rep (fun m k i ↦ (reg m k i).contDiffOn)
    weak hω hθ (fun m ↦ mul_nonneg (hn m) energyThreshold_nonneg) j (fun _ : Unit ↦ x)
    (fun _ ↦ 1) 0 (decayWeight j x) cap (decayWeight_nonneg j x)
  simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, zero_sub, abs_neg, abs_zero,
    zero_add] at price
  rw [← price]
  apply forall_congr'; intro t
  apply forall_congr'; intro ht
  apply forall_congr'; intro _
  apply forall_congr'; intro a
  apply forall_congr'; intro ha
  apply forall_congr'; intro _
  rw [FiniteRankData.duhamelSum, rep.localResidualOperator_residualOperator_eq_sub hP loc reg
    regular stream numerical weak ht (fun m ↦ (ha m).continuousOn) j hx, mul_comm]
  simp only [FiniteRankData.tabulatedResidual, PerturbationState.sub_component, Pi.sub_apply]

/-- The two sites belong to one signed observation before the absolute density integral.
The fixed profile offset is charged once, outside that integral. -/
theorem Budgets.residual_edge_test_iff_mass {P : FrozenProfile} {D : FiniteRankData}
    (B : Budgets D) (hP : P.Spec) (sep : D.HasSeparatedModes) (loc : LocalEvolutionSpec P D)
    (hs : SpaceTimeSpec P D B.spaceTime) (weak : D.HasWeakEvolution P)
    (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0) (hn : ∀ m, 0 ≤ B.spaceTime.coefficient m)
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (cap : ℝ) :
    let edge (W : PerturbationState) := W.component j x * holderWeight j x -
      W.component j z * holderWeight j z
    B.TestsResidualEdge P j x z cap (D.tabulatedResidual P) ↔
      (holderScale j : ℝ) * holderGap j (x - z) * (|edge (P.localResidual D.approx)| +
        D.residualObservationMass P (fun m ↦ B.spaceTime.coefficient m * energyThreshold)
          edge) ≤ cap := by
  intro edge
  rw [← B.testsResidualEdge_iff_numerical hP sep loc weak j hx hz cap]
  obtain ⟨rep, reg, -, -, -, -, -⟩ := sep.exists_numericalSeparated
  have price := hs.residual_samples_test_iff hP rep (fun m k i ↦ (reg m k i).contDiffOn)
    weak hω hθ (fun m ↦ mul_nonneg (hn m) energyThreshold_nonneg) j ![x, z]
    ![holderWeight j x, -holderWeight j z] (edge (P.localResidual D.approx))
    ((holderScale j : ℝ) * holderGap j (x - z)) cap
    (mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _))
  simpa [Budgets.TestsResidualEdge, Fin.sum_univ_two, edge, sub_eq_add_neg] using price

private theorem rates_of_numerical {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (numerical : NumericalBounds P D B) : P.jetRateOmega < 0 ∧ P.jetRateTheta < 0 := by
  have neg : P.vorticityRate + 100 * (energyThreshold : ℝ) < 0 :=
    numerical.scalar.vorticityRate_add_lt
  exact P.jetRates_neg (by linarith [energyThreshold_nonneg]) numerical.farField.spatialRate_nonneg

/-- Every formerly certified instance has exactly its old budget, on and off the tested domain.
This uses the reverse implication of each observation test, not just a sufficient majorant. -/
theorem Budgets.forStoppedProfile_eq_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    (raw : Budgets D) (hP : P.Spec) (C : Certificates P D (raw.forProfile P)) :
    raw.forStoppedProfile P = raw.forProfile P := by
  let B := raw.forProfile P
  obtain ⟨hω, hθ⟩ := rates_of_numerical C.toNumericalBounds
  apply raw.forStoppedProfile_eq
  · intro j x hx
    exact (B.residual_point_test_iff_mass hP C.separated C.localEvolutionSpec C.spaceTimeSpec
      C.spaceTime.hasWeakEvolution hω hθ C.coefficient_nonneg j hx _).mp
        (C.residualOperator_ge j x hx)
  · intro j x hx z hz order distinct
    exact (B.residual_edge_test_iff_mass hP C.separated C.localEvolutionSpec C.spaceTimeSpec
      C.spaceTime.hasWeakEvolution hω hθ C.coefficient_nonneg j hx hz _).mp
        (C.holderResidualEdge j x hx z hz order distinct)

/-- The five headline implications use the same exact atom and density prices as the signed
regional margins. No assumption about all continuous stopped histories is needed. -/
theorem Certificates.ofProfile {P : FrozenProfile} {D : FiniteRankData} (raw : Budgets D)
    (hP : P.Spec) (spec : D.Spec P (raw.forStoppedProfile P))
    (velocity : VelocityEstimates P D (raw.forStoppedProfile P))
    (numerical : NumericalBounds P D (raw.forStoppedProfile P)) :
    Certificates P D (raw.forStoppedProfile P) := by
  let B := raw.forStoppedProfile P
  have space : SpaceTimeCertificates P D B.strainDamping B.spaceTime :=
    ⟨spec.spaceTimeSpec, numerical.spaceTimeBounds⟩
  obtain ⟨hω, hθ⟩ := rates_of_numerical numerical
  refine ⟨spec, velocity, numerical,
    fun _ hx axis ↦ ((raw.withResidualMass P).withFrozenPoisson P).closedFullTransport P axis hx,
    fun f _ hx ↦ (raw.withResidualMass P).poissonVelocity_le_forProfile P f hx, ?_, ?_⟩
  · intro j x hx
    apply (B.residual_point_test_iff_mass hP spec.separated spec.localEvolutionSpec
      spec.spaceTimeSpec space.hasWeakEvolution hω hθ numerical.coefficient_nonneg j hx _).mpr
    exact NonlinearTableBudget.le_pointFloor raw.forcingInput.residualOperator
      (raw.residualPointMass P) j hx
  · intro j x hx z hz order distinct
    apply (B.residual_edge_test_iff_mass hP spec.separated spec.localEvolutionSpec
      spec.spaceTimeSpec space.hasWeakEvolution hω hθ numerical.coefficient_nonneg j hx hz _).mpr
    exact le_chargeOnOrderedPairs (region := fun x z ↦ x ∈ quadrant ∧ z ∈ quadrant)
      raw.holderResidualPair (raw.residualEdgeMass P) j ⟨hx, hz⟩ order distinct

end Boussinesq.BoundaryBlowup
