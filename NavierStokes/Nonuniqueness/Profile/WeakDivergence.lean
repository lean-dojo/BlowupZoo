/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.OriginContinuity
public import PDE.Fluid.Incompressible.RemovableDivergence

/-!
# Global weak incompressibility of the reconstructed candidate

The Cartesian reconstruction is continuous at the origin and classically
divergence free elsewhere. Removing the single derivative exception gives
the global distributional divergence identity for every finite input array.
This does not claim classical differentiability at the origin or numerical
certificates for the candidate's residual or linearized spectrum.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Assumption 1: the condition `div U = 0`, in the weak sense across the origin.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

/-- The exact finite coefficient reconstruction is incompressible globally in
distributions, including its continuous extension through the origin. -/
theorem CandidateCoefficients.distributionallyDivergenceFree_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) :
    IncompressibleFlow.DistributionallyDivergenceFree B.cartesianVelocity := by
  apply IncompressibleFlow.distributionallyDivergenceFree_of_continuous_off_countable
    (n := 2) (s := {0}) B.continuous_cartesianVelocity (Set.countable_singleton 0)
  · intro x hx
    exact B.differentiableAt_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)
  · intro x hx
    exact B.divergence_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)

end NavierStokes.SpectralProfile
