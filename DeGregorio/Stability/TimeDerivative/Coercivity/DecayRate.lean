/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ScalarClosure
public import DeGregorio.LinearStability.Estimates.Nonlinear

/-!
# The time-decay margin at the paper energy threshold

The proved velocity estimate is `|u_x| ≤ 36 E`. At `E ≤ 1/2000`, the coercive bound
`deriv_energy_le_of_amplitude` therefore leaves the half-energy decay rate
`(456 - 72 B - M) / 2000`, where `B` bounds the logarithmic weight derivative
and `M` bounds the four-term time interaction. The rate is positive when `72 B + M < 456`.

These scalar calculations do not certify either spatial bound; `MixedMoment.Canonical`
certifies `B = 4` and `M = 160`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12: the linear decay `0.3` of (12.3) and the nonlinear bound
  `Q < 0.15` of Section 12.3, which leave the rate `0.15` of (12.1).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity

open _root_.DeGregorio.LinearStability

/-- The half-energy decay rate at the paper energy threshold `E = 1/2000`: the linear decay
`3/10` minus the velocity and moment losses, which are proportional to `E`. -/
def decayRate (B M : ℝ) : ℝ :=
  Certificates.energyDecay -
    ((nonlinearTransportConstant B + 2) * 36 + M) * Certificates.energyThreshold

/-- Exact scalar accounting for the canonical time-energy estimate. -/
theorem timeEnergyCoefficient_eq (B M : ℝ) :
    ((nonlinearTransportConstant B + 2) * 36 + M) * Certificates.energyThreshold =
      3 / 10 - decayRate B M :=
  (sub_sub_cancel _ _).symm

end DeGregorio.Stability.TimeDerivative.Coercivity
