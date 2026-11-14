/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.History.Local

/-!
# The history trace matches the forward solve

The forward datum is the history coordinate velocity `ξ_t(t0)`, as in (3.30). The two velocities
agree at `t0`, with the same frame on both intervals.

## Main definitions

* `Euler.TransversePacketJoin.pastVelocity`, `Euler.TransversePacketJoin.futureVelocity`: the
  velocity on the history and forward intervals.
* `Euler.TransversePacketJoin.pastDerivative`, `Euler.TransversePacketJoin.futureDerivative`,
  `Euler.TransversePacketJoin.pastPressure`, `Euler.TransversePacketJoin.futurePressure`: the time
  derivative and the pressure on the two intervals.

## Main results

* `Euler.TransversePacketJoin.velocity_match`: the two velocities agree at `t0`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderRectangular Euler.PacketProfileRecursion
  Euler.TransversePacketProvider
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The history-interval velocity. -/
@[expose] def pastVelocity : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  B.velocityPath (G.initial τ hτ hτT.le)

/-- The forward-interval velocity. -/
@[expose] def futureVelocity : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((G.tail τ hτ.le hτT).velocityPath (forwardInitial τ hτ hτT B G))

/-- The history-interval time derivative. -/
@[expose] def pastDerivative : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  B.derivativePath (G.initial τ hτ hτT.le)

/-- The forward-interval time derivative. -/
@[expose] def futureDerivative : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((G.tail τ hτ.le hτT).derivativePath (forwardInitial τ hτ hτT B G))

/-- The history-interval pressure. -/
@[expose] def pastPressure : C(Icc (0 : ℝ) τ,CylinderL2 P ℝ) :=
  B.pressurePath (G.initial τ hτ hτT.le)

/-- The forward-interval pressure. -/
@[expose] def futurePressure : C(Icc (0 : ℝ) (D.T-τ),CylinderL2 P ℝ) :=
  (G.tail τ hτ.le hτT).pressurePath (forwardInitial τ hτ hτT B G)

/-- The spatial translation orbit of the history-interval velocity is smooth. -/
theorem pastVelocity_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (pastVelocity τ hτ hτT B G)) :=
  B.velocityPath_orbit (G.initial τ hτ hτT.le)

/-- The spatial translation orbit of the forward-interval velocity is smooth. -/
theorem futureVelocity_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (futureVelocity τ hτ hτT B G)) :=
  (G.tail τ hτ.le hτT).velocityPath_orbit (forwardInitial τ hτ hτT B G)

/-- The spatial translation orbit of the history-interval time derivative is smooth. -/
theorem pastDerivative_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (pastDerivative τ hτ hτT B G)) :=
  B.derivativePath_orbit (G.initial τ hτ hτT.le)

/-- The spatial translation orbit of the forward-interval time derivative is smooth. -/
theorem futureDerivative_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (futureDerivative τ hτ hτT B G)) :=
  (G.tail τ hτ.le hτT).derivativePath_orbit (forwardInitial τ hτ hτT B G)

/-- The spatial translation orbit of the history-interval pressure is smooth. -/
theorem pastPressure_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (pastPressure τ hτ hτT B G)) :=
  B.pressurePath_orbit (G.initial τ hτ hτT.le)

/-- The spatial translation orbit of the forward-interval pressure is smooth. -/
theorem futurePressure_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (futurePressure τ hτ hτT B G)) :=
  (G.tail τ hτ.le hτT).pressurePath_orbit (forwardInitial τ hτ hτT B G)

/-- The forward velocity starts from the history velocity. -/
theorem velocity_match : pastVelocity τ hτ hτT B G ⟨τ,hτ.le,le_rfl⟩ =
    futureVelocity τ hτ hτT B G ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let th : Icc (0 : ℝ) (D.initial τ hτ hτT.le).T := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.tail τ hτ.le hτT).T := ⟨0,le_rfl,(D.tail τ hτ.le hτT).T_pos.le⟩
  have hQ : (D.initial τ hτ hτT.le).frame.field th = (D.tail τ hτ.le hτT).frame.field tf := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change D.F.field ⟨τ,hτ.le,hτT.le⟩ x (D.R v : ℝ^3) =
      D.F.field ⟨τ+0,by linarith,by linarith⟩ x (D.R v : ℝ^3)
    simp only [add_zero]
  change fullOperatorMap P ((D.initial τ hτ hτT.le).frame.field th)
    (B.coordinatePath (G.initial τ hτ hτT.le) th) =
      fullOperatorMap P ((D.tail τ hτ.le hτT).frame.field tf)
        ((Euler.SourceCylinderEquation.coordinates P D.support D.support_measurable
          (D.tail τ hτ.le hτT).T (D.tail τ hτ.le hτT).T_pos.le (D.tail τ hτ.le hτT).frame
          (D.tail τ hτ.le hτT).frameDerivative (D.tail τ hτ.le hτT).frameLower
          (D.tail τ hτ.le hτT).frameLower_pos (D.tail τ hτ.le hτT).frame_lower
          (G.tail τ hτ.le hτT).path (forwardInitial τ hτ hτT B G).value tf :
            Supported P U D.support D.support_measurable) : CylinderL2 P U)
  dsimp only [tf]
  erw [Euler.SourceCylinderEquation.coordinates_initial,hQ]
  rfl

end Euler.TransversePacketJoin
