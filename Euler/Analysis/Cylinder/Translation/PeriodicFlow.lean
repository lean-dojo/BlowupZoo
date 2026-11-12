/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Cover.Descent.Basic
public import Euler.Analysis.Bounded.Flow.Periodicity

/-!
# Descent of periodic flows

The flow of a cover velocity field that is invariant under deck translations commutes with them, so
it descends to a continuous cylinder flow with two-sided inverse, the cocycle law and joint
continuity in time. Volume-preserving cover flows descend to measure-preserving cylinder flows.

## Main definitions

* `flow`: the descended cylinder flow from time `s` to time `t`

## Main results

* `flow_deck`: the cover flow commutes with deck translations
* `flow_measurePreserving`: volume-preserving cover flows descend to measure-preserving cylinder
  flows

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPeriodicFlow

open Set Function MeasureTheory Euler.LiftedGradientSpace Euler.CylinderCoverDescent

variable (P : ℝ) [Fact (0 < P)] (V : Euler.BoundedLipschitzFlow.Data LiftTangent)
  (hV : ∀ (c : AddSubgroup.zmultiples P) t z,
    V.velocity t (z.1, (c : ℝ) + z.2) = V.velocity t z)

include hV in
omit [Fact (0 < P)] in
/-- The cover flow commutes with deck translations. -/
theorem flow_deck (s t : ℝ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    V.flow s t (z.1,(c : ℝ)+z.2) = ((V.flow s t z).1,(c : ℝ)+(V.flow s t z).2) := by
  have shift (w : LiftTangent) : w+(0,(c : ℝ)) = (w.1,(c : ℝ)+w.2) := by
    apply Prod.ext <;> simp [add_comm]
  have hp : ∀ r w, V.velocity r (w+(0,(c : ℝ)))=V.velocity r w := by
    intro r w
    rw [shift]
    exact hV c r w
  simpa only [shift] using V.flow_add_eq (0,(c : ℝ)) hp s t z

/-- The descended cylinder flow from time `s` to time `t`. -/
@[expose] def flow (s t : ℝ) : LiftDomain P → LiftDomain P := descendMap P (V.flow s t)

include hV in
/-- Volume-preserving cover flows descend to measure-preserving cylinder flows. -/
theorem flow_measurePreserving (s t : ℝ) (hf : MeasurePreserving (V.flow s t) volume volume) :
    MeasurePreserving (flow P V s t) (liftMeasure P) (liftMeasure P) :=
  descendMap_measurePreserving P (V.flow s t) (flow_deck P V hV s t) hf

end Euler.CylinderPeriodicFlow
