/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Transition
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Bounds

/-! # The certified canonical time derivative decay budget

The weight has logarithmic constant four. Checked continuum and integral
bounds supply the mixed moment constant 160. Together with the sharp velocity
estimate at the paper energy threshold, these leave half-energy decay rate
`1/250`, hence energy decay rate `1/125`.

The fixed-profile coercivity certificate and the local evolution and
spatial trajectory assumptions remain explicit.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 12, the estimate (12.1), here with the rate `1/250` in place of
  `0.15`.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Canonical

open Profiles Set _root_.DeGregorio.LinearStability

/-- Time energy decays at rate `1/125`; all fixed moment and weight-logarithm
bounds have been discharged. The trajectory assumptions include `E ≤ 1/2000`. -/
theorem energy_le_exp
    {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (profile : ProfileCertificate (-(interpolatedVelocity exactSlopes) 10 / 10))
    (evolution : ∀ s ∈ Icc a b, LocalEvolution g s)
    (slice : ∀ s ∈ Ico a b, SpatialSlice g s) :
    ∀ s ∈ Icc a b,
      energy g s ≤ energy g a * Real.exp (-(1 / 125 : ℝ) * (s - a)) :=
  energy_le_exp_of_mixed_moment_targets profile Moments.moment_integral_bounds
    (fun _ hx ↦ Majorant.coefficientMajorant_le hx)
    (by norm_num : (0 : ℝ) ≤ 4) le_rfl
    (fun _ hx ↦ logBound_energyWeight_exactSlopes_four hx) evolution slice

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Canonical
