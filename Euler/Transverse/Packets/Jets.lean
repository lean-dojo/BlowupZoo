/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Transverse.Packets.Provider

/-!
# The forward provider in the packet jet equation

The fields produced by the forward provider satisfy the packet jet equation, which is (3.29)
written in terms of sliced jets.

## Main results

* `Forcing.jet_equation`: the forward solution satisfies the packet jet equation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.PacketPointJets

open Euler.PacketProfileRecursion

/-- The angular component of the pressure jet is the angular derivative of the pressure. -/
private theorem pressureJet_angle_derivative (p : ScalarField) (t : ℝ) (x : ℝ^3) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : ℝ^3 × ℝ ↦ p (t,y)) (x,θ)) :
    (pressureJet p (t,(x,θ))).2 angleDirection = deriv (fun s ↦ p (t,(x,s))) θ := by
  rw [pressureJet_angle]
  have hi : HasDerivAt (fun s : ℝ ↦ (x,s)) (0,1) θ :=
    (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  exact (hp.hasFDerivAt.comp_hasDerivAt θ hi).deriv.symm

/-- The fast pressure term of the jet equation is `m ∂θπ`. -/
theorem fastPressure_pressureJet (m : ℝ^3) (p : ScalarField) (t : ℝ) (x : ℝ^3) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : ℝ^3 × ℝ ↦ p (t,y)) (x,θ)) :
    fastPressure m (pressureJet p (t,(x,θ))) = deriv (fun s ↦ p (t,(x,s))) θ • m := by
  change (pressureJet p (t,(x,θ))).2 angleDirection • m = _
  rw [pressureJet_angle_derivative p t x θ hp]

end Euler.PacketPointJets

namespace Euler.TransversePacketProvider

open Set Euler.PacketPointJets Euler.PacketProfileRecursion
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The time component of the sliced jet of the velocity is its time derivative. -/
private theorem slicedJet_time (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) D.T) (G.vector I) (t,(x,θ))).2 timeDirection =
      G.vectorDerivative I (t,(x,θ)) :=
  slicedJet_time_eq _ _ _ _ ((uniqueDiffOn_Icc D.T_pos) _ t.property)
    (G.vector_hasDerivWithinAt I t x θ)

/-- The forward solution satisfies the high-frequency jet equation
`A_t + MA + m ∂θπ = f` used in the grade recursion. -/
theorem jet_equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) (G.vector I) (t,(x,θ)))+
      fastPressure (D.normalField (t, (x, θ))) (pressureJet (G.scalar I) (t, (x, θ))) =
        raw (t, (x, θ)) := by
  change (slicedJet (Icc (0 : ℝ) D.T) (G.vector I) (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (G.vector I (t,(x,θ)))+_ = _
  rw [G.slicedJet_time I,fastPressure_pressureJet _ (G.scalar I) t x θ
    ((G.scalar_spatial_smooth I t).differentiable (by simp) (x,θ))]
  exact G.equation I t x θ

end Forcing

end Euler.TransversePacketProvider
