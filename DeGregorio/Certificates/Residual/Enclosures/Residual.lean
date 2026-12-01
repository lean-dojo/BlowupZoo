/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.Velocity

/-!
# Absolute enclosures of the candidate stationary residual

The normalization is exactly `c = -u(10)/10`. The residual uses the candidate
profile and its Hilbert velocity. The interval formula preserves this choice
and evaluates the profile jets exactly inside each open Hermite panel.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Equation (4.5), the residual `F(ω̄)`, with the normalization (4.2) and `L = 10`.
-/

@[expose] public section

open PDE.Analysis CAS.Splines CAS.Continuum
open RationalInterval

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The profile agrees with the Hermite polynomial throughout the closed panel. -/
theorem interpolatedProfile_eq_panel (slopes : Fin 8001 → ℝ) (i : Fin 8000)
    {x : ℝ} (hx : x ∈ Set.Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    interpolatedProfile slopes x = (profilePanel slopes i).eval x :=
  (referenceInput slopes).compactOddProfile_eq_piece referenceMesh
    referenceMesh_endpoints.1 (referenceInput_endpoints slopes).1 i hx

/-- The candidate's exact common rescaling coefficient. -/
noncomputable def candidateNormalization : ℝ :=
  -interpolatedVelocity GlobalReplay.candidateSlopes 10 / 10

/-- The candidate's stationary residual in equation (4.5). -/
noncomputable def candidateResidual (x : ℝ) : ℝ :=
  (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x) *
      interpolatedProfile GlobalReplay.candidateSlopes x -
    (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) *
      deriv (interpolatedProfile GlobalReplay.candidateSlopes) x

end DeGregorio.Certificates.Residual
