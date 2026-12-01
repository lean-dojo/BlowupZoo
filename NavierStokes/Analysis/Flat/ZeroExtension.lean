/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Flat.Cutoff
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Flat edges beat every inverse power

Waves and covariance coefficients that switch on through a flat edge are extended by zero across
it. The derivative of such an extension at the edge vanishes because a Gaussian bound
`C edge c δ / δ^N` with one extra inverse power still tends to zero.

## Main results

* `edge_div_pow_tendsto_zero`: `edge c δ / δ^N` tends to zero at `0`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace NavierStokes.FlatZeroExtension

open FlatCutoff

/-- The flat edge divided by any natural power tends to zero at the edge. -/
theorem edge_div_pow_tendsto_zero {c : ℝ} (hc : 0 < c) (N : ℕ) :
    Tendsto (fun δ : ℝ ↦ edge c δ / δ ^ N) (𝓝 0) (𝓝 0) := by
  simpa only [iteratedDeriv_zero] using weighted_iteratedDeriv_tendsto_zero hc 0 N

end NavierStokes.FlatZeroExtension
