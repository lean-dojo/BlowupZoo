module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Observed
public import BoussinesqBlowup.Boundary.Stability.ModeErrors

/-!
# Compatibility of the numerical price with the physical edge

## Motivation
Can an existing numerical residual price still supply the assembled edge in (D.14a)?

## The idea
The derivative and stopped comparisons bound the same evolving edge. Take their minimum,
then add the fixed profile edge and take the signed difference.

## Main results
* `Budgets.testsResidualEdge_of_price` (all): the former numerical price gives the physical test.

## Relations
Uses `enorm_sub_localResidualOperator_mul_le` and `residualPair_le_of_price`.

## What stays open
No numerical edge or rectangular price is verified here.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE IncompressibleFlow
open scoped ENNReal

/-- Both old path majorants control the same evolving field, so the numerical price also
controls the signed physical edge. No assembled-edge certificate is used in this direction. -/
theorem Budgets.testsResidualEdge_of_price {P : FrozenProfile} {D : FiniteRankData} (B : Budgets D)
    (hP : P.Spec) (R : D.SeparatedSolution) {d : ℝ}
    (hspace : SpaceTimeCertificates P D d B.spaceTime)
    (hloc : LocalEvolutionCertificates P D B.localEvolution)
    (hvel : VelocityCertificates D.approx B.velocity)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    (hs : ∀ m k, IsHalfPlaneStream (R.field m k).omega (R.stream m k))
    (hn : ∀ m k, IsHalfPlaneStream (fun y ↦ -laplacian (R.numericalStream m k) y)
      (R.numericalStream m k))
    (herr : B.localEvolution.modeErrorControl B.velocity.gamma
      (fun m ↦ B.spaceTime.coefficient m * energyThreshold) ≤
        ENNReal.ofReal B.localEvolution.modeErrorBound ∧
      0 ≤ B.localEvolution.modeErrorBound) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hrow : B.PaysResidualPrice P j x z (B.holderResidualPair j x z)) :
    B.TestsResidualEdge P j x z (B.holderResidualPair j x z) := by
  intro t ht _ a ha hab
  let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
    H.component j z * holderWeight j z
  let w := (holderScale j : ℝ) * holderGap j (x - z)
  let G := P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)
  have hold : ‖edge G‖ₑ ≤ B.residualPairBound P j x z := by
    rw [← one_mul (B.residualPairBound P j x z)]
    apply Budgets.enorm_sub_le_residualPairBound (G := fun y ↦ G.component j y * holderWeight j y)
      _ hx hz
    intro u hu v hv
    rw [one_mul]
    exact R.enorm_sub_localResidualOperator_mul_le hP hspace hloc hvel
      h3 h4 hs hn ht (fun m s _ ↦ hab m s) (fun m ↦ (ha m).continuousOn)
      herr.2 herr.1 j (convex_quadrant.segment_subset hu hv)
  have h := R.residualPair_le_of_price hP hspace.hasWeakEvolution
    (fun m k i ↦ (h3 m k i).contDiffOn)
    ht (q := 1) le_rfl (fun m ↦ (ha m).continuousOn) (fun m s _ ↦ by simpa using hab m s)
    j hrow (by simpa using hold)
  calc _ ≤ w * (|edge (P.localResidual D.approx)| + |edge G|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _)
            (mul_nonneg (holderScale_nonneg _) (holderGap_nonneg _ _))
       _ ≤ _ := by simpa only [mul_add, one_mul] using h

end Boussinesq.BoundaryBlowup
