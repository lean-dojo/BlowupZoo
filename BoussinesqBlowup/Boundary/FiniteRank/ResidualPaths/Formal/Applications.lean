module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Direct
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.NumericalEdge
public import BoussinesqBlowup.Boundary.FiniteRank.CoefficientBounds
import BoussinesqBlowup.Boundary.Analysis.HolderGap
import BoussinesqBlowup.Boundary.Analysis.StrainBound

/-!
# The point and pair projections of the stopped residual

## Motivation
Which observations need a separate cap on the velocity of the mode Poisson error?

## The idea
At one site test with zero fixed offset. At two sites keep the signed profile edge as offset.
The correction to the numerical stream is subtracted before taking either observation.

## Main results
* `residualPoint_le_of_late_bracket` (all): the scaled one-point forcing component.
* `residualPair_le_of_certificates` (all): the fixed and evolving parts of the relaxed edge.

## Relations
Uses `weighted_residual_samples_le_of_late_test` and `FiniteRankData.numericalBracket_edge`.

## What stays open
An archived test that assigns the Poisson correction to another row needs a budget transfer.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

open Set

/-- The late corrected brackets bound the decaying one-point residual at any relaxation scale,
including zero. No global envelope for the Poisson error occurs on either side. -/
theorem residualPoint_le_of_late_bracket {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (R : D.SeparatedSolution) (C : Certificates P D B)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {a : D.Mode → ℝ → ℝ} {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) (cap : ℝ)
    (test : ∀ u, 0 ≤ u → (∀ m, D.stoppingTime m ≤ u) → ∀ b : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (b m)) → (∀ m s, |b m s| ≤ B.spaceTime.coefficient m * energyThreshold) →
        |(D.tabulatedResidual P b u).component j x| * decayWeight j x ≤ cap) :
    |(P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)).component j x| *
      decayWeight j x ≤ q * cap := by
  have hE := C.spaceTime.hasWeakEvolution
  have hs := R.weighted_residual_samples_le_of_late_test hP hreg hE j (fun _ : Unit ↦ x)
    (fun _ ↦ 1) 0 (decayWeight j x) cap (decayWeight_nonneg j x)
    (fun m ↦ mul_nonneg (C.coefficient_nonneg m) energyThreshold_nonneg) ht hq ha hc
  simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, zero_sub, abs_neg, abs_zero,
    mul_zero, zero_add] at hs
  rw [mul_comm]
  apply hs
  intro u hu hstop b hb hbc
  have he := FiniteRankData.numericalBracket_edge hP C.separated C.localEvolutionSpec hE hu
    (fun m ↦ (hb m).continuousOn) j hx hx 1 0
  simp only [mul_one, mul_zero, sub_zero] at he
  rw [he, mul_comm]
  simpa only [FiniteRankData.tabulatedResidual, PerturbationState.sub_component, Pi.sub_apply]
    using test u hu hstop b hb hbc

/-- At scale at least one the fixed edge costs no more than its scaled value. The signed
certificate consequently pays both terms even before the last mode stops. -/
theorem residualPair_le_of_certificates {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (R : D.SeparatedSolution) (C : Certificates P D B)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {a : D.Mode → ℝ → ℝ} {t q : ℝ} (ht : 0 ≤ t) (hq : 1 ≤ q)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0)
    (hne : x ≠ z) :
    let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
      H.component j z * holderWeight j z
    let value := edge (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t))
    let w := (holderScale j : ℝ) * holderGap j (x - z)
    w * |edge (P.localResidual D.approx)| + w * |value| ≤
      q * B.holderResidualPair j x z := by
  intro edge value w
  have hw : 0 ≤ w := mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _)
  have hE := C.spaceTime.hasWeakEvolution
  have test := (B.testsResidualEdge_iff_numerical hP C.separated C.localEvolutionSpec hE j
    hx hz _).2 (C.holderResidualEdge j x hx z hz hxz hne)
  have hs := R.weighted_residual_samples_le_of_late_test hP hreg hE j ![x, z]
    ![holderWeight j x, -holderWeight j z] (edge (P.localResidual D.approx)) w
    (B.holderResidualPair j x z) hw
    (fun m ↦ mul_nonneg (C.coefficient_nonneg m) energyThreshold_nonneg) ht (zero_le_one.trans hq)
    ha hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg,
    ← sub_eq_add_neg] at hs
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left (abs_nonneg _) hq)
    |value|) hw).trans (hs test)

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution
