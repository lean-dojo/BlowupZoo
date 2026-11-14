/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Evolution.State

/-!
# Sobolev data of a parent evolution

The H³ stability estimate needs the Eulerian velocity and force of an evolution as smooth L² fields
whose jets are continuous in time in every Sobolev order. `SobolevData` records these fields and
their agreement with the evolution, and `SobolevData.restrictTime` restricts them to shorter
initial time intervals.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 17.1 and 19.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set EulerLpTranslation Euler.TimeIntervalRestriction

/-- Sobolev data over an evolution `E`: smooth L² fields for velocity and force at each time,
equal pointwise to `E.velocity` and `E.force`, with L² jets of every order continuous in
time. -/
structure SobolevData {A : Parent} (E : Evolution A) where
  /-- The Eulerian velocity at time `t` as a smooth L² field. -/
  velocity : Icc (0 : ℝ) A.T → SmoothL2Field ℝ^3
  /-- The pressure gradient at time `t` as a smooth L² field. -/
  force : Icc (0 : ℝ) A.T → SmoothL2Field ℝ^3
  /-- On [0,T], the stored smooth L² velocity agrees pointwise with the Eulerian velocity. -/
  velocity_match : ∀ (t : Icc (0 : ℝ) A.T) x, E.velocity (t,x)=(velocity t).field x
  /-- On [0,T], the stored smooth L² force agrees pointwise with the pressure gradient. -/
  force_match : ∀ (t : Icc (0 : ℝ) A.T) x, E.force t x=(force t).field x
  /-- Every velocity derivative jet varies continuously in its L² space over [0,T]. -/
  velocity_continuous : ∀ n, Continuous (fun t ↦ (velocity t).jetLp n)
  /-- Every pressure-gradient derivative jet varies continuously in its L² space over [0,T]. -/
  force_continuous : ∀ n, Continuous (fun t ↦ (force t).jetLp n)

namespace SobolevData

variable {A : Parent} {E : Evolution A} (S : SobolevData E)

/-- The Sobolev data of the evolution restricted to `[0,T]`. -/
def restrictTime (T : ℝ) (hT : 0 < T) (hTA : T ≤ A.T) :
    SobolevData (E.restrictTime T hT hTA) where
  velocity t := S.velocity (initialInclusion A.T T hTA t)
  force t := S.force (initialInclusion A.T T hTA t)
  velocity_match t x := S.velocity_match (initialInclusion A.T T hTA t) x
  force_match t x := S.force_match (initialInclusion A.T T hTA t) x
  velocity_continuous n := (S.velocity_continuous n).comp (initialInclusion A.T T hTA).continuous
  force_continuous n := (S.force_continuous n).comp (initialInclusion A.T T hTA).continuous

end SobolevData
end Euler.ParentPacketFrames
