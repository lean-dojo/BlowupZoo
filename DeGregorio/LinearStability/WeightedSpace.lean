/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Weight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Weighted energy in the Chen–Hou–Huang estimate

`weightedEnergy` is the quadratic energy of equation (4.7): the integral of `ω² φ` over
`(0, L)` against the singular weight `φ` of Section 4.2.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the weight (4.6) and the energy `⟨ω², φ⟩` of (4.7).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The displayed quadratic energy in equation (4.7). -/
def weightedEnergy (L e f : ℝ)
    (chiOrigin chiRight omegaBar omegaBarX omega : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 L,
    omega x ^ 2 * energyWeight L e f chiOrigin chiRight omegaBar omegaBarX x

end

end DeGregorio.LinearStability
