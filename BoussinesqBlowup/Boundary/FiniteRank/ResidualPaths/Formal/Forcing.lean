module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Forcing
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Edge

/-!
# The stopped mode budget in the corrected forcing

## Motivation
Can the two residual rows in the Hölder forcing be paid by one observed edge?

## The idea
Subtract the profile and evolving residual at each endpoint before taking their weighted
difference. Keep the initial and stopping atoms with the profile and integrate the signed
edge of the evolution error, before taking its absolute value at each time.

## Main results
* `signedHolderForcing_le_of_stopped_edges` (all separated solutions): the forcing bound
  without separate budgets for the profile and the evolving residual.

## Relations
Uses `signedHolderForcing_le_of_assembledEdge` and `abs_offset_sub_residual_edge_le`.

## What stays open
The computed rectangular rows must pay the atom and time-integral costs on the same path.
-/

@[expose] public noncomputable section

open Set MeasureTheory
namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

/-- Use the actual separated response, including every mode's stopping atom, in the
forcing row. Only the assembled residual is differenced; it is not charged twice. -/
theorem signedHolderForcing_le_of_stopped_edges {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (sep : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((sep.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) {C : D.Mode → ℝ}
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (j : Fin 3) (base : Bool) (x z : ℝ^2)
    (W : PerturbationState) (ψ R : ℝ^2 → ℝ) (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) :
    let V := ∑ m, duhamel (a m) (D.solution m) t
    let F := P.localResidual D.approx
    let G := P.localResidualOperator (residualOperator P D a t) V
    let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
      H.component j z * holderWeight j z
    let atom := fun m ↦ a m t * edge (D.solution m 0 - D.range P m) +
      if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * edge (D.jump m) else 0
    let density := fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m)
    let gap := holderGap j (x - z)
    let μ := (holderScale j : ℝ)
    let tr := fun y ↦ holderWeightTransport j (velocityField U) y * W.component j y *
      holderWeight j y
    (∀ y ∈ ({x, z} : Set (ℝ^2)), R y - (P.modifiedBadTerm D.approx W ψ).component j y =
      (stretchTerm U c W).component j y + (jetCorrectedVelocityTerm U c V).component j y +
        F.component j y - G.component j y) →
    μ * |P.signedHolderForcing D.approx j base (velocityField U) W ψ R x z| ≤
      μ * |P.linearHolderForcing D.approx j base W ψ x z| + μ * |(tr x - tr z) * gap| +
        μ * gap * |edge (stretchTerm U c W)| + μ * gap * |edge (jetCorrectedVelocityTerm U c V)| +
        μ * gap * (|edge F - ∑ m, atom m| + ∑ m, C m * ∫ s in 0..t, |edge (density m s)|) := by
  intro V F G edge atom density gap μ tr hR
  let Q := fun y ↦ F.component j y - G.component j y
  have h := P.signedHolderForcing_le_of_assembledEdge D.approx j base W V ψ (Q := Q)
    (U := U) (c := c) (x := x) (z := z) (fun y hy ↦ (hR y hy).trans (by dsimp [Q]; ring))
  have he : Q x * holderWeight j x - Q z * holderWeight j z = edge F - edge G := by
    dsimp only [Q, edge]; ring
  dsimp only at h
  rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sep.abs_offset_sub_residual_edge_le hP hreg hE ht ha hc j x z (holderWeight j x)
      (holderWeight j z) (edge F))
    (mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j (x - z)))))

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution
