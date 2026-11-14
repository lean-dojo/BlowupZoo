/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The radial speed of the evaluation map

The physical evaluation map (6.3) is `Y = v_r r^{d_r} + v_t t (mod ℤ²)`. Its radial derivative
is `d_r r^{d_r - 1} v_r`, which gives the operator `∂_r + d_r r^{d_r - 1} L_abs` of (6.4). The
scalar factor `d_r r^{d_r - 1}` is `radialSpeed`. Corrections depending on `Y` are supported
away from the axis, so it is only used for `r > 0`.

## Main definitions

* `radialSpeed`: the radial speed `d r^{d-1}` of the evaluation map.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: equations (6.3) and (6.4).
-/

public section

noncomputable section

namespace NavierStokes.GraphCalculus

/-- The radial speed `d r^{d-1}` of the evaluation map (6.3), i.e. `∂_r (r^d)`. -/
def radialSpeed (d r : ℝ) : ℝ := d * r ^ (d - 1)

end NavierStokes.GraphCalculus
