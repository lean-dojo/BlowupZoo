/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ScalarClosure
public import PDE.Analysis.Stability.EnergyBarrier

/-!
# Preservation of the De Gregorio energy threshold

The energy estimate has rate `-3 E² / 10 + 2 C E³ + 2 error E` with the proved
spatial coefficient `C = 100`. For a squared forcing norm below
`maxForcingEnergy = 2.5 × 10⁻⁹`, LeanPDE's energy barrier with the constants
`Certificates.stabilityBudget` preserves `E² ≤ E_*²` on a closed time interval.
The differential inequality is needed only on this sublevel.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, the sufficient condition (4.48) for closing the bootstrap; supplementary
  material, Section 11, the bootstrap with the threshold `E_* = 5 · 10⁻⁴`.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability

open Certificates

/-- For the proved spatial coefficient `100`, any squared direct forcing
norm below `2.5 × 10⁻⁹` preserves the threshold. -/
theorem energySquared_le_threshold_of_small_forcing
    {e rate : ℝ → ℝ} {a b error : ℝ}
    (he : ContinuousOn e (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt e (rate t) (Ici t) t)
    (hbound : ∀ t ∈ Ico a b, e t ≤ energyThreshold ^ 2 →
      rate t ≤ -energyDecay * e t +
        2 * nonlinearCoefficient * √(e t) ^ 3 + 2 * error * √(e t))
    (herror : error ^ 2 < maxForcingEnergy)
    (hinit : e a ≤ energyThreshold ^ 2) :
    ∀ t ∈ Icc a b, e t ≤ energyThreshold ^ 2 :=
  PDE.Analysis.Stability.energySquared_le_of_error_sq_lt
    stabilityBudget_valid.radius_pos stabilityBudget_valid.gap_pos he hderiv hbound
    herror hinit

end DeGregorio.Stability
