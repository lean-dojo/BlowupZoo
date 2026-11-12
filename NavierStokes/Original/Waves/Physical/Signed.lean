/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Physical.SignedPrimaryData

/-!
# Band views of signed quotient waves

The signed waves of Step 2 in the proof of Proposition 9.6 cancel the current stress request. In
each band view the wave is built from the band's own coefficients, but all views are transported
from one reference band and cover through `Views.map`, so they share the absolute-lift primary
pulse and covariance matrix. Compatibility is stated in the lifted coordinates, before any
restriction to a physical graph.

## Main definitions

* `PrimaryData.Views`: the reference scale and cover of a primary column with the scales, covers
  and frequencies of all band views.
* `PrimaryData.Views.map`: the change of cylinder coordinates from a band to the reference band,
  with the weights `Views.velocity`, `Views.clock` and `Views.normal`.
* `PrimaryData.Views.StateData`: the current state, background and integration domain of a signed
  wave, with the coherence between each band and the reference band.
* `PrimaryData.Views.StateData.referenceRequest`: the stress request of the reference state.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhysicalResidualBridge (Cylinder)

noncomputable section

namespace NavierStokes.PhysicalSignedWave

open Set Function Filter Matrix HarmonicCalculus WeightedClasses
open ProblemStatement CommonCoverSolve TorusInverse
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace PrimaryData

variable {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (B : PrimaryData U) (reference : ℕ)

/-- One physical reference scale and cover for this primary column, with the scales, covers
and frequencies of all band views. Band backgrounds are primitive data. -/
structure Views (B : PrimaryData U) (reference : ℕ) where
  /-- The exponent `h` of the chart scales. -/
  exponent : ℝ
  /-- The band scale `Q` of the reference band. -/
  referenceScale : ℝ
  /-- The scale of the reference band is positive. -/
  referenceScale_pos : 0 < referenceScale
  /-- The cover index of the reference band. -/
  referenceCover : ℕ
  /-- The band scale of band `n`. -/
  scale : ℕ → ℝ
  /-- The scale of every band is positive. -/
  scale_pos : ∀ n, 0 < scale n
  /-- The cover index of band `n`. -/
  cover : ℕ → ℕ
  /-- Every band cover index is at most the reference cover index. -/
  cover_le : ∀ n, cover n ≤ referenceCover
  /-- The carrier frequency of band `n`. -/
  frequency : ℕ → ℝ
  /-- Every band carrier frequency is nonzero. -/
  frequency_ne : ∀ n, frequency n ≠ 0
  /-- The strip on which the waves are built. -/
  strip : StripData Cylinder
  /-- The graph directions of the cylinder coordinates. -/
  directions : LinearWaveBounds.GraphDirections Cylinder
  /-- The background wave coefficients. -/
  background : LinearWaveBounds.WaveCoefficients Cylinder

namespace Views

variable {B reference} (V : B.Views reference)

/-- The change of cylinder coordinates from band `n` to the reference band. -/
noncomputable def map (n : ℕ) : Cylinder →L[ℝ] Cylinder :=
  PhysicalParticularWave.cylinderChange V.exponent (V.scale n) V.referenceScale
    (V.referenceCover - V.cover n)

/-- The velocity weight of band `n` relative to the reference band. -/
noncomputable def velocity (n : ℕ) : ℝ :=
  PhysicalParticularWave.velocityWeight V.exponent (V.scale n) V.referenceScale

/-- The clock weight of band `n` relative to the reference band. -/
noncomputable def clock (n : ℕ) : ℝ :=
  PhysicalParticularWave.clockWeight V.exponent (V.scale n) V.referenceScale

/-- The normal-motion weight of band `n` relative to the reference band. -/
noncomputable def normal (n : ℕ) : ℝ :=
  PhysicalParticularWave.normalWeight (V.scale n) V.referenceScale (V.frequency n)
    (B.base.frequency reference)

/-! ## The current-state request -/

/-- The current state, background and integration domain of a signed wave, together with
the coherence between each band and the reference band. All fields concern data fixed
before the signed wave is constructed. -/
structure StateData (V : B.Views reference) where
  /-- The stress patch of the request. -/
  patch : SignedStressPrimitive.Patch
  /-- The correction context of the bands. -/
  context : CorrectionState.Context Point
  /-- The correction context read in the reference band. -/
  referenceContext : CorrectionState.Context Point
  /-- The current correction state. -/
  current : CorrectionState.State Point
  /-- The current state read in the reference band. -/
  referenceState : CorrectionState.State Point
  /-- The chart-scaling exponent is positive. -/
  exponent_pos : 0 < V.exponent
  /-- The chart-scaling exponent is smaller than one half. -/
  exponent_lt_half : V.exponent < 1 / 2
  /-- The open set of band `n` on which state and context agree with the reference. -/
  domain : ℕ → Set Point
  /-- The state-coherence domain of every band is open. -/
  domain_open : ∀ n, IsOpen (domain n)
  /-- The current and reference states satisfy the chart-scaling identities on each domain. -/
  state_coherent : ∀ n, PhysicalResidualNaturality.StateOn (domain n)
    (requestChart V.exponent (V.scale_pos n) V.referenceScale_pos (V.referenceCover - V.cover n))
    (V.velocity n) (PhysicalParticularWave.ratioPower (V.scale n) V.referenceScale (1 / 2))
    current referenceState n reference
  /-- The current and reference contexts satisfy the chart-scaling identities on each domain. -/
  context_coherent : ∀ n, PhysicalResidualNaturality.ContextOn (domain n)
    (requestChart V.exponent (V.scale_pos n) V.referenceScale_pos (V.referenceCover - V.cover n))
    (V.velocity n) (PhysicalParticularWave.ratioPower (V.scale n) V.referenceScale (1 / 2))
    context referenceContext n reference
  /-- Every point of the wave strip has positive physical time. -/
  time_pos : ∀ x ∈ V.strip.domain, 0 < x.1.2.1.2
  /-- The coherence domains contain every radial and auxiliary fiber over strip slow points. -/
  fibers : ∀ n x, x ∈ V.strip.domain → ∀ r Y,
    (r, ((x.1.2.1.2, x.1.2.1.1), Y)) ∈ domain n
  /-- Open sets of reference slow parameters containing the chart image of the strip. -/
  referenceSlow : ℕ → Set Plane
  /-- Each reference slow-parameter domain is open. -/
  referenceSlow_open : ∀ n, IsOpen (referenceSlow n)
  /-- The transformed slow coordinate of each strip point lies in its reference domain. -/
  referenceSlow_mem : ∀ n x, x ∈ V.strip.domain →
    slowChange V.exponent (V.scale n) V.referenceScale (x.1.2.1.2, x.1.2.1.1) ∈ referenceSlow n
  /-- The reference angular residual is smooth on each lifted slow domain. -/
  reference_theta_smooth : ∀ n, ContDiffOn ℝ ∞
    (referenceState.thetaResidual referenceContext reference)
    (PhysicalMeanDomain.slowDomain (referenceSlow n))
  /-- The reference axial residual is smooth on each lifted slow domain. -/
  reference_axial_smooth : ∀ n, ContDiffOn ℝ ∞
    (referenceState.axialResidual referenceContext reference)
    (PhysicalMeanDomain.slowDomain (referenceSlow n))
  /-- The reference angular residual is periodic on each reference slow domain. -/
  reference_theta_periodic : ∀ n, PhysicalMeanDomain.PeriodicOn (referenceSlow n)
    (referenceState.thetaResidual referenceContext reference)
  /-- The reference axial residual is periodic on each reference slow domain. -/
  reference_axial_periodic : ∀ n, PhysicalMeanDomain.PeriodicOn (referenceSlow n)
    (referenceState.axialResidual referenceContext reference)

namespace StateData

variable {V} (D : V.StateData)

/-- The stress request of the reference state. -/
noncomputable def referenceRequest : ℕ → Cylinder → Vec2 :=
  stateRequest B.strip D.patch V.exponent D.referenceContext D.referenceState

end StateData

end Views

end PrimaryData

end NavierStokes.PhysicalSignedWave
