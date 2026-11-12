/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Iteration.OffplaneJetExtensions
import NavierStokes.Iteration.Mixed.CandidateAssembly
import NavierStokes.Actual.Mean.StageData
import NavierStokes.Mean.Gauge.Potential.Tail
import NavierStokes.Base.Slow.Base.Endpoint
import NavierStokes.Actual.Iteration.StageEstimates

/-!
# Off-plane endpoint obligations of the candidate stages

At a point `x` off the plane `x₂ = 0` whose endpoint root lies below `qbig`, the mixed
candidate assembly needs a one-sided extension of every potential, direct angular and
pressure stage. `EndpointInputs` records the three families of extensions. The candidate
construction discharges it from the germ representations of the stages.
-/

noncomputable section

namespace NavierStokes.SelectedEndpointInputs

open ProblemStatement

/-- One-sided extensions of all potential stages `A j`, direct angular stages `V j`
and pressure stages `P j` at every off-plane point whose endpoint root
`endpointRoot (2h) x₂` lies below `qbig`. -/
structure EndpointInputs (h qbig : ℝ) (A V : ℕ → VelocityField) (P : ℕ → PressureField) : Prop where
  /-- Extensions of the potential stages. -/
  potential : ∀ x : ℝ^3, x 2 ≠ 0 → EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig →
    ∀ j, Nonempty (JointResidualLimits.OneSidedExtension (A j) x)
  /-- Extensions of the direct angular stages. -/
  direct : ∀ x : ℝ^3, x 2 ≠ 0 → EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig →
    ∀ j, Nonempty (JointResidualLimits.OneSidedExtension (V j) x)
  /-- Extensions of the pressure stages. -/
  pressure : ∀ x : ℝ^3, x 2 ≠ 0 → EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig →
    ∀ j, Nonempty (JointResidualLimits.OneSidedExtension (P j) x)

end NavierStokes.SelectedEndpointInputs
