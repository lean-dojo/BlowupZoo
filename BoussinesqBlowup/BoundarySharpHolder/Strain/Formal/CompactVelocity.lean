import BoussinesqBlowup.Boundary.Stream.HalfPlaneStream
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.CompactStreamJet

/-!
# The strain-free velocity of a compact half-plane stream

## Motivation
Which linear term must be subtracted from the velocity before sending a stream cutoff to infinity?

## The idea
The compact Green representation gives the first derivatives up to the wall. The interior mixed
derivative tends to the quadrant moment, so its negative is the horizontal strain at the origin.

## Main results
* `strainFreeVelocity_eq_of_compact` (all compact streams under the two-power bound): the origin
  strain and the two undifferentiated velocity components, with the Part I signs.

## Relations
Uses `GreenFunction.greenRepresentation_of_contDiffOn_halfPlane` and
`IncompressibleFlow.tendsto_mixedDeriv_compactStream`.

## What stays open
The uncut stream and its three differentiated velocity components require additional estimates.
-/

noncomputable section

open MeasureTheory Set Filter Topology IncompressibleFlow GreenFunction PotentialTheory.Planar
open SobolevSpace

namespace Boussinesq.BoundaryBlowup

/-- For a compact Dirichlet stream, the actual strain is minus the mixed quadrant moment of
its odd power-bounded source. Substituting this jet in the closed-half-plane Green formula
fixes the signs of both undifferentiated components without assuming smoothness of the source. -/
theorem strainFreeVelocity_eq_of_compact {ψ ω : ℝ^2 → ℝ}
    (hu : ContDiffOn ℝ 2 ψ (closure (HalfSpace.upper 2))) (hc : HasCompactSupport ψ)
    (hb : ∀ x ∈ HalfSpace.boundary 2, ψ x = 0)
    (hf : EqOn (fun y ↦ -PDE.laplacian ψ y) ω (HalfSpace.upper 2))
    (hodd : ∀ y : ℝ^2, 0 < y 1 → ω (PDE.Common.coordinateReflection 0 y) = -ω y)
    {a b M : ℝ} (ha : 0 < a) (hbpos : 0 < b)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |ω y| * (‖y‖ ^ (-a) + ‖y‖ ^ b) ≤ M) :
    streamStrain ψ = -mixedCoefficient ω ∧ ∀ (x : ℝ^2), 0 ≤ x 1 →
      strainFreeVelocity ψ .u x =
        -(∫ y, gradientKernel 1 (x - y) * oddHalfSpaceExtension ω y) + mixedCoefficient ω * x 0 ∧
      strainFreeVelocity ψ .v x =
        (∫ y, gradientKernel 0 (x - y) * oddHalfSpaceExtension ω y) -
          mixedCoefficient ω * x 1 := by
  have hlim := tendsto_mixedDeriv_compactStream hu hc hb hf hodd ha hbpos hM
  rw [← upperHalfPlane_eq_halfSpaceUpper] at hlim
  have := neBot_upperHalfPlane
  have hstrain : streamStrain ψ = -mixedCoefficient ω := congrArg Neg.neg hlim.limUnder_eq
  refine ⟨hstrain, fun x hx ↦ ?_⟩
  have hg := (greenRepresentation_of_contDiffOn_halfPlane hu hc hb hf).2
  rw [HalfSpace.closure_upper_two] at hg
  simp only [strainFreeVelocity, hstrain, (hg 0 x hx).2, (hg 1 x hx).2, neg_mul, sub_neg_eq_add]
  exact ⟨trivial, (sub_eq_add_neg ..).symm⟩

end Boussinesq.BoundaryBlowup
