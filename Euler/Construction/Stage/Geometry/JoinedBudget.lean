/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry.ControlledGrowth
public import Euler.Packets.Parent.PhysicalBudgets

/-!
# The joined packet budget from the activation geometry

For an interior activation time `τ > 0`, `sourceGrowthProfile` fixes by choice the growth
profile `g` produced by `halfBall_controlledGrowth`, for use in the joined packet budget
`Euler.PacketParentPhysicalBudgets.joinedBudget`. The propagator bound for `g` and the bound on
`α g` are the hypothesis §3.2 (iii) of Proposition 3.1, so they come from the geometry of
Proposition 4.1 rather than being assumed; the label bounds of the source fields stay as inputs
of `joinedBudget`. The history data `H` of the guards is not an input of the budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2; Propositions 3.1 and 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 2 to 6 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.Guards

open Set ContinuousLinearMap Euler.PacketSourcePropagator Euler.TransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (J : Guards hτ hτT P H)
  (hball : (1 / 2 : ℝ) ≤ J.radius)

/-- The growth profile of the interior stage on `[0, T - τ]`, chosen from
`halfBall_controlledGrowth`. -/
@[expose] def sourceGrowthProfile : C(Icc (0 : ℝ) (D.T-τ), ℝ) :=
  (J.halfBall_controlledGrowth hball).choose

/-- The chosen growth profile is positive. -/
theorem sourceGrowthProfile_pos (t : Icc (0 : ℝ) (D.T - τ)) :
    0 < J.sourceGrowthProfile hball t := (J.halfBall_controlledGrowth hball).choose_spec.1 t

/-- The chosen growth profile equals one at the activation time. -/
theorem sourceGrowthProfile_initial :
    J.sourceGrowthProfile hball ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩=1 :=
  (J.halfBall_controlledGrowth hball).choose_spec.2.1

/-- The chosen growth profile satisfies the propagator bound on the half ball with constant
`P.growthCost = 560 Θ¹⁰/ε`. -/
theorem sourceGrowthProfile_propagator :
    PhysicalGrowth (D.tail τ hτ.le hτT) Euler.PacketParentPhysicalBudgets.halfBall
      (J.sourceGrowthProfile hball) P.growthCost :=
  (J.halfBall_controlledGrowth hball).choose_spec.2.2.1

/-- The bound `α g(t) ≤ 8 exp 6 · δ hchild / s₀` along the chosen growth profile. -/
theorem sourceGrowthProfile_amplitude (t : Icc (0 : ℝ) (D.T - τ)) :
    J.primaryAmplitude hball*J.sourceGrowthProfile hball t ≤
      8*Real.exp 6*J.δ*J.hchild/P.rayScale hτ hτT :=
  (J.halfBall_controlledGrowth hball).choose_spec.2.2.2 t

end Euler.PacketSourceGeometry.Guards
