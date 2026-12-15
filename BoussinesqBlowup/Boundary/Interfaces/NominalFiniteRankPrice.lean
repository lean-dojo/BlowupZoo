module

public import BoussinesqBlowup.Boundary.Interfaces.NonlinearBudget
public import BoussinesqBlowup.Boundary.Stability.ModifiedSystem

/-!
# The finite-rank forcing at a prescribed nominal history

## Motivation
Which one-point observation of the finite-rank forcing must the numerical input price?

## The idea
Keep the profile fixed and price the jet-corrected forcing at one point, using the continuous
coefficient history of the stream reconstruction. An upper bound on the separate factors is
sufficient but not necessary.

## Main results
* `FrozenProfile.HasNominalFiniteRankPrice` (family): the price on nominal tests.
* `FiniteRankNonlinearCertificates.nominal_of_envelope` (all): the separated price suffices.

## Relations
The planar and cylinder splits spend `Certificates.hasNominalFiniteRankPrice`.

## What stays open
Identification of the physical price with the numerical output.
-/

@[expose] public noncomputable section

open Set

namespace Boussinesq.BoundaryBlowup

/-- Price the physical forcing on the specified set of observations. -/
def FrozenProfile.HasNominalFiniteRankPriceOn (profile : FrozenProfile) (data : FiniteRankData)
    (caps : data.Mode → ℝ) (price : Fin 3 → ℝ^2 → ℝ) (region : Set (ℝ^2)) : Prop :=
  ∀ (time : ℝ), 0 ≤ time → ∀ (coeff : data.Mode → ℝ → ℝ) (rem whole : PerturbationState)
    (first both : ℝ^2 → ℝ), (∀ m, ContinuousOn (coeff m) (Icc 0 time)) →
    (∀ m, ∀ r ∈ Icc 0 time, |coeff m r| ≤ caps m) →
    energy₄ rem whole ≤ ENNReal.ofReal energyThreshold → IsTangentiallyOdd rem.omega →
    IsHalfPlaneStream rem.omega first →
    (∀ y, both y = first y + (∑ m, streamDuhamel (coeff m) (data.solutionStream m) time) y) →
    streamStrain both = strainAtOrigin whole.omega → ∀ i, ∀ x ∈ region,
    |(profile.modifiedNonlinearTerm (data.duhamelSum coeff time) both).component i x| *
      decayWeight i x ≤ price i x

/-- The one-point physical forcing bound at radius one. The profile and its Poisson error
are fixed; continuity and caps are imposed on the prescribed history, not on independent
maximizers of the separate product factors. -/
def FrozenProfile.HasNominalFiniteRankPrice (profile : FrozenProfile) (data : FiniteRankData)
    (caps : data.Mode → ℝ) (price : Fin 3 → ℝ^2 → ℝ) : Prop :=
  profile.HasNominalFiniteRankPriceOn data caps price quadrant

/-- The comparison envelope made from the separate factor tables. -/
def FiniteRankNonlinearBudget.nominalEnvelope (bw : FiniteRankNonlinearBudget) (P : FrozenProfile)
    (bf : ForcingBudget) (i : Fin 3) (x : ℝ^2) : ℝ :=
  bw.bound bf (scalarScale 2 * energyThreshold + |P.poissonStrain|) i x * decayWeight i x

/-- The former pointwise table comparison upgrades any nominal envelope to the physical price.
This implication does not take a certificate bundle. -/
theorem FiniteRankNonlinearCertificates.nominal_of_envelope {P : FrozenProfile} {D : FiniteRankData}
    {bf : ForcingBudget} {bw : FiniteRankNonlinearBudget} {caps : D.Mode → ℝ}
    (old : FiniteRankNonlinearCertificates P bf bw)
    (envelope : P.HasNominalFiniteRankPrice D caps (bw.nominalEnvelope P bf)) :
    P.HasNominalFiniteRankPrice D caps bf.finiteRankNonlinear := by
  intro time ht coeff rem whole first both hc hb energy odd stream split strain i x hx
  have bound := envelope time ht coeff rem whole first both hc hb energy odd stream split strain
  exact (bound i x hx).trans (old.finiteRankNonlinear i x hx)

end Boussinesq.BoundaryBlowup
