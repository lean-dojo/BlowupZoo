/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Bounded.Flow.Continuity

/-!
# Bounded Lipschitz flow data from a velocity on a time interval

A continuous path `u : [0,T] → (E →ᵇ E)` of bounded velocities, each `K`-Lipschitz, defines flow
data on all of `ℝ` by freezing the velocity at the endpoints through `projIcc`. The speed bound is
the sup norm of `u`. On `[0,T]` the extended velocity is `u` itself (`ofTimeInterval_velocity`), so
ODE statements proved for the extended data hold for the original velocity there.
`Euler.Analysis.Smooth.Flow.Banach` uses this to build flows of smooth velocity paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open Set Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace Euler.BoundedLipschitzFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The flow data of a velocity path on `[0,T]`, extended to all times by its endpoint values,
with Lipschitz constant `K` and speed bound `‖u‖`. -/
@[expose] def ofTimeInterval (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E →ᵇ E)) (K : ℝ≥0)
    (hLip : ∀ t, LipschitzWith K (u t)) : Data E where
  velocity t x := u (projIcc 0 T hT t) x
  continuous := by fun_prop
  lipschitzConstant := K
  lipschitz t := hLip (projIcc 0 T hT t)
  speedBound := ‖u‖₊
  speed t x := ((u (projIcc 0 T hT t)).norm_coe_le_norm x).trans
    (u.norm_coe_le_norm (projIcc 0 T hT t))

omit [NormedSpace ℝ E] in
/-- On `[0, T]` the velocity of the flow data is the given velocity path `u`. -/
@[simp] theorem ofTimeInterval_velocity (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E →ᵇ E)) (K : ℝ≥0)
    (hLip : ∀ t, LipschitzWith K (u t)) (t : Icc (0 : ℝ) T) (x : E) :
    (ofTimeInterval T hT u K hLip).velocity t x = u t x := by
  simp only [ofTimeInterval, projIcc_of_mem _ t.property]

end Euler.BoundedLipschitzFlow
