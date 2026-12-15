module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.NumericalEdge

/-!
# Recovering the point test from separate mode-error bounds

## Motivation
Does a formerly valid local residual budget pass the combined test without changing its cap?

## The idea
Use the separate bounds on the exact operator first. Identify its value with the signed
numerical bracket only after both parts have been priced on the same actual history.

## Main results
* `tabulatedResidual_le_of_separate` (all): the old comparison implies the point test.

## Relations
Uses `abs_localResidualOperator_mul_le` and `localResidualOperator_residualOperator_eq_sub`.

## What stays open
The joint comparison need not bound either summand by itself.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set

/-- The separate envelopes are a sufficient way to establish the new test at any nonnegative
time, with the same nonnegative cap. They are not required for consuming the test. -/
theorem Budgets.tabulatedResidual_le_of_separate {P : FrozenProfile} {D : FiniteRankData}
    (B : Budgets D) (hP : P.Spec) (sep : D.HasSeparatedModes) {damp : ℝ}
    (space : SpaceTimeCertificates P D damp B.spaceTime)
    (loc : LocalEvolutionCertificates P D B.localEvolution)
    (vel : VelocityCertificates D.approx B.velocity)
    (ctrl : B.localEvolution.modeErrorControl B.velocity.gamma
      (fun m ↦ B.spaceTime.coefficient m * energyThreshold) ≤
        ENNReal.ofReal B.localEvolution.modeErrorBound) (hn : 0 ≤ B.localEvolution.modeErrorBound)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) (cap : ℝ) (hcap : 0 ≤ cap)
    (row : ENNReal.ofReal (decayWeight j x) * B.residualOperatorEnvelope j x +
      ENNReal.ofReal (P.badTermBound (decayWeight j) 0
        (fun f ↦ max (B.velocity.sup f 2 x) 0 * B.localEvolution.modeErrorBound) j x) ≤
          ENNReal.ofReal cap) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ B.spaceTime.coefficient m * energyThreshold) :
    |(D.tabulatedResidual P a t).component j x| * decayWeight j x ≤ cap := by
  obtain ⟨rep, fields, -, -, streams, regular, numerical⟩ := sep.exists_numericalSeparated
  have bound := rep.abs_localResidualOperator_mul_le hP space loc vel fields regular streams
    numerical ht hc ha hn ctrl j hx
  have paid := (ENNReal.ofReal_le_ofReal_iff hcap).mp (bound.trans row)
  rw [FiniteRankData.duhamelSum, rep.localResidualOperator_residualOperator_eq_sub hP
    loc.toLocalEvolutionSpec fields regular streams numerical space.hasWeakEvolution ht ha j hx]
    at paid
  simpa only [FiniteRankData.tabulatedResidual, PerturbationState.sub_component, Pi.sub_apply]
    using paid

end Boussinesq.BoundaryBlowup
