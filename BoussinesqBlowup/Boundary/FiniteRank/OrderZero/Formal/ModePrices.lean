module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.LegPrice

/-!
# Replacing the two optional mode-velocity prices

## Motivation
Do the old upper tables still imply the combined tests, at their original margins?

## The idea
An old table dominates the very integral whose real value now enters the comparison. Both
one-point checks are monotone in that value. For each ordered pair use monotonicity of the
three envelopes at the same two endpoints. No estimate changes a coefficient or history.

## Main results
* `NonlinearTableCertificates.ofModePrices` (all): sufficient upper tables imply the physical tests.

## Relations
Uses `NonlinearTableBudget.envelopes_mono_prices` and `NonlinearTableBudget.BoundsModePrices`.

## What stays open
The comparison supplies neither a numerical interval for the integral nor the total margin.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

/-- Old upper tables suffice in all of the nonlinear comparisons without raising the cap.
Only nonnegativity of the unchanged spatial range factors is used. -/
theorem NonlinearTableCertificates.ofModePrices {D : FiniteRankData} (P : FrozenProfile)
    (B : Budgets D) {pairBudget : NonlinearHolderBudget} (value : VelocityComponent → ℝ^2 → ℝ)
    (pair : VelocityComponent → ℝ^2 → ℝ^2 → ℝ)
    (prices : (B.nonlinearTables.withModePrices value pair).BoundsModePrices D B.spaceTime)
    (old : NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime B.forcing
      B.finiteRankNonlinear pairBudget (B.nonlinearTables.withModePrices value pair))
    (range : ∀ y ∈ quadrant, ∀ k, 0 ≤ B.finiteRankNonlinear.range k y ∧
      ∀ l, 0 ≤ B.finiteRankNonlinear.rangeDeriv k l y) :
    NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime B.forcing
      B.finiteRankNonlinear pairBudget B.nonlinearTables := by
  have lower {cost : ENNReal} {height : ℝ} (bound : cost ≤ ENNReal.ofReal height ∧ 0 ≤ height) :
      cost.toReal ≤ height := (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound.1).trans_eq
    (ENNReal.toReal_ofReal bound.2)
  have one f y (hy : y ∈ quadrant) : B.nonlinearTables.finiteVelocity f y ≤ value f y :=
    lower (prices.finiteVelocity_ge f y hy)
  have two f x (hx : x ∈ quadrant) z (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
      B.nonlinearTables.finiteVelocityIncrement f x z ≤ pair f x z :=
    lower (prices.finiteVelocityIncrement_ge f x hx z hz hxz hne)
  have height f x (hx : x ∈ quadrant) :
      B.nonlinearTables.velocityEnvelope B.velocity B.poissonError B.forcing f x ≤
      (B.nonlinearTables.withModePrices value pair).velocityEnvelope B.velocity B.poissonError
        B.forcing f x := add_le_add_right (add_le_add_right (one f x hx) _) _
  have env j x (hx : x ∈ quadrant) z (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :=
    B.nonlinearTables.envelopes_mono_prices B.velocity B.poissonError P B.forcing
      B.finiteRankNonlinear (low := P.poissonLegPrice D.approx)
      (high := P.poissonLegPrice D.approx) j hx hz value pair (fun f ↦ one f x hx)
      (fun f ↦ one f z hz) (fun f ↦ two f x hx z hz hxz hne) (fun _ ↦ le_rfl)
      (fun q ↦ ⟨NonlinearTableBudget.stateFactorValue_nonneg _ j hx (range x hx) q,
        NonlinearTableBudget.stateFactorValue_nonneg _ j hz (range z hz) q⟩)
  exact {
    toNonlinearEnvelopeInputs := {
      strainFlow_ge := old.strainFlow_ge
      gradientMax_ge := old.gradientMax_ge
      derivativeMax_ge := old.derivativeMax_ge
      strainFreeGradient_ge := fun k x hx ↦
        (height _ x hx).trans (old.strainFreeGradient_ge k x hx)
      velocity_ge := fun l x hx ↦ (height _ x hx).trans (old.velocity_ge l x hx)
      transportRatio_ge := old.transportRatio_ge
      strainFreeRatio_ge := old.strainFreeRatio_ge }
    velocityIncrement_ge := old.velocityIncrement_ge
    holderStretch_ge := fun j x hx z hz hxz hne ↦
      (env j x hx z hz hxz hne).1.trans (old.holderStretch_ge j x hx z hz hxz hne)
    holderTransport_ge := fun j x hx z hz hxz hne ↦
      (env j x hx z hz hxz hne).2.1.trans (old.holderTransport_ge j x hx z hz hxz hne)
    holderFiniteRank_ge := fun j x hx z hz hxz hne ↦
      (env j x hx z hz hxz hne).2.2.trans (old.holderFiniteRank_ge j x hx z hz hxz hne) }

end Boussinesq.BoundaryBlowup
