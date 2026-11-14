/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Carrier.TransportBase
import NavierStokes.Original.Actual.Cycle.Parameters

/-!
# Carrier transport for the canonical cycle parameters

The geometry and support statements of the carrier transport are proved in
`SelectedCarrierTransportBase`, which sits below the stage controls, and are re-exported here.
The transport cutoff is the cutoff of the canonical particular parameters.

## Main results

* `canonical_cutoff`: the cutoff of the canonical particular parameters is the native cutoff at
  the label clock.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedCarrierTransport

open Set Function
open CorrectionInitialization CorrectionInitialization.SelectedPrimary

export SelectedCarrierTransportBase
  (Parameter Index associatedPoint parameterDomain Ordered slowCore referenceLength
   referenceLength_pos clock clock_pos spatialLabel referenceGeometry gap geometry
   reference_refine coordinates_clock activeSlowCore canonicalSourceRegion
   labelCarrier_iff_canonicalSourceRegion cutoff cutoff_eq_native geometry_outer_injective)

variable {B N0 : ℕ}

/-- The transport domain is the domain of the initialization geometry. -/
@[simp] theorem domain_eq :
    SelectedCarrierTransportBase.domain = SelectedInitialization.geometry.domain := rfl

/-- The transport label carrier is the initialization label carrier. -/
@[simp] theorem labelCarrier_eq (l : Index B N0) (n : ℕ) :
    SelectedCarrierTransportBase.labelCarrier l n = SelectedInitialization.labelCarrier l n := rfl

/-- The cutoff of the canonical particular parameters is the native cutoff at the label
clock. -/
theorem canonical_cutoff (l : Index B N0) (n : ℕ) :
    (SelectedParticularStageControls.canonicalParameters (l.2, l.1)).cutoff n =
      SelectedGaussianCoverage.nativeCutoff slots.radius (referenceLength l)
        slots.radius_pos (referenceLength_pos l) (clock l n) :=
  SelectedCarrierTransportBase.cutoff_eq_native l n

end NavierStokes.SelectedCarrierTransport
