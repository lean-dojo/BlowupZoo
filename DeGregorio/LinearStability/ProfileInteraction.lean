/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Interaction

/-!
# Cancellation of the profile interaction against the singular weight

The singular energy weight of the De Gregorio stability estimate (`energyWeight` in `Weight`) is
the explicit kernel

```text
K(x) = -x⁻³ - e x⁻¹ - f · 2x / (L² - x²)
```

divided by a combination of the profile `ω̄` and its derivative, built from the origin and
right-endpoint profile factors `ω̄ - x ω̄_x / 5` and `ω̄ - (x - L) ω̄_x / 3` glued by the cutoffs.
The two profile pieces `I₁₂ + I₂₂` of the interaction decomposition in `Interaction` contain
exactly that combination as a factor, so multiplying by the weight cancels it and leaves
`(c_ω + u_x) ω K`, with `u` the velocity of the perturbation: the cancellation of equation (4.18)
of Chen, Hou and Huang. The cancellation is pointwise wherever the profile combination is
nonzero.

## Main results

* `originProfileIntegrand_add_rightProfileIntegrand`: the pointwise cancellation.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2.2, equation (4.18).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open MeasureTheory Set

noncomputable section

/-- Pointwise cancellation of the two profile terms against the energy weight. -/
theorem originProfileIntegrand_add_rightProfileIntegrand
    {L e f cOmega x : ℝ}
    {uX omegaBar omegaBarX omega chiOrigin chiRight : ℝ → ℝ}
    (hprofile :
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x ≠ 0) :
    originProfileIntegrand cOmega
          uX omegaBar omegaBarX omega
          (energyWeight L e f chiOrigin chiRight omegaBar omegaBarX)
          chiOrigin x +
        rightProfileIntegrand L cOmega
          uX omegaBar omegaBarX omega
          (energyWeight L e f chiOrigin chiRight omegaBar omegaBarX)
          chiRight x =
      (cOmega + uX x) * omega x * singularKernel L e f x := by
  have hcancel :=
    profileCombination_mul_energyWeight
      (L := L) (e := e) (f := f) (x := x)
      (chiOrigin := chiOrigin) (chiRight := chiRight)
      (omegaBar := omegaBar) (omegaBarX := omegaBarX) hprofile
  calc
    originProfileIntegrand cOmega
          uX omegaBar omegaBarX omega
          (energyWeight L e f chiOrigin chiRight omegaBar omegaBarX)
          chiOrigin x +
        rightProfileIntegrand L cOmega
          uX omegaBar omegaBarX omega
          (energyWeight L e f chiOrigin chiRight omegaBar omegaBarX)
          chiRight x =
      (cOmega + uX x) * omega x *
        (profileCombination L chiOrigin chiRight omegaBar omegaBarX x *
          energyWeight L e f chiOrigin chiRight omegaBar omegaBarX x) := by
      unfold originProfileIntegrand rightProfileIntegrand profileCombination
      ring
    _ = (cOmega + uX x) * omega x * singularKernel L e f x := by
      rw [hcancel]

end

end DeGregorio.LinearStability
