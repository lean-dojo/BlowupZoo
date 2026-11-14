/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Matching.Trace
public import Euler.Analysis.Time.Gluing.Elapsed.Naturality
import Euler.Transverse.Packets.Data.CylinderFields

/-!
# The joined forced transverse path

The history and forward paths are joined using their matching traces at `t0`. The result has a
continuous time derivative across the junction, and its translation orbit is smooth in the
uniform time-path topology.

## Main definitions

* `Euler.TransversePacketJoin.velocityPath`, `Euler.TransversePacketJoin.derivativePath`,
  `Euler.TransversePacketJoin.pressurePath`: the joined paths.

## Main results

* `Euler.TransversePacketJoin.velocityPath_time`: the joined velocity is differentiable in time
  on the whole closed interval.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.PacketProfileRecursion Euler.TransversePacketProvider Euler.ElapsedTimePathGluing
  Euler.VolterraConvolution
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The joined velocity path. -/
@[expose] def velocityPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastVelocity τ hτ hτT B G) (futureVelocity τ hτ hτT B G)
    (velocity_match τ hτ hτT B G)

/-- The joined time-derivative path. -/
@[expose] def derivativePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastDerivative τ hτ hτT B G) (futureDerivative τ hτ hτT B G)
    (derivative_match τ hτ hτT B G)

/-- The joined pressure path. -/
@[expose] def pressurePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  join D.T τ hτ.le hτT.le (pastPressure τ hτ hτT B G) (futurePressure τ hτ hτT B G)
    (pressure_match τ hτ hτT B G)

/-- The spatial translation orbit of the velocity path is smooth. -/
theorem velocityPath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (velocityPath τ hτ hτT B G)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G)
    (pastVelocity_orbit τ hτ hτT B G) (futureVelocity_orbit τ hτ hτT B G)

/-- The spatial translation orbit of the time-derivative path is smooth. -/
theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (derivativePath τ hτ hτT B G)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G)
    (pastDerivative_orbit τ hτ hτT B G) (futureDerivative_orbit τ hτ hτT B G)

/-- The spatial translation orbit of the pressure path is smooth. -/
theorem pressurePath_orbit :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (pressurePath τ hτ hτT B G)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (pressure_match τ hτ hτT B G)
    (pastPressure_orbit τ hτ hτT B G) (futurePressure_orbit τ hτ hτT B G)

/-- On the history interval `[0, τ]`, the velocity path agrees with its history-interval value. -/
theorem velocityPath_left (t : Icc (0 : ℝ) τ) :
    velocityPath τ hτ hτT B G ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastVelocity τ hτ hτT B G t :=
  join_left D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G) t

/-- On the history interval `[0, τ]`, the time-derivative path agrees with its history-interval
value. -/
theorem derivativePath_left (t : Icc (0 : ℝ) τ) :
    derivativePath τ hτ hτT B G ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastDerivative τ hτ hτT B G t :=
  join_left D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G) t

/-- On the history interval `[0, τ]`, the pressure path agrees with its history-interval value. -/
theorem pressurePath_left (t : Icc (0 : ℝ) τ) :
    pressurePath τ hτ hτT B G ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastPressure τ hτ hτT B G t :=
  join_left D.T τ hτ.le hτT.le _ _ (pressure_match τ hτ hτT B G) t

/-- On the forward interval `[τ, T]`, the velocity path agrees with its forward-interval value. -/
theorem velocityPath_right (t : Icc τ D.T) :
    velocityPath τ hτ hτT B G ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureVelocity τ hτ hτT B G
        ⟨(t : ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G) t

/-- On the forward interval `[τ, T]`, the time-derivative path agrees with its forward-interval
value. -/
theorem derivativePath_right (t : Icc τ D.T) :
    derivativePath τ hτ hτT B G ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureDerivative τ hτ hτT B G
        ⟨(t : ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G) t

/-- On the forward interval `[τ, T]`, the pressure path agrees with its forward-interval value. -/
theorem pressurePath_right (t : Icc τ D.T) :
    pressurePath τ hτ hτT B G ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futurePressure τ hτ hτT B G
        ⟨(t : ℝ)-τ, sub_nonneg.mpr t.property.1, sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (pressure_match τ hτ hτT B G) t

/-- The joined velocity path has the joined derivative path as its time derivative on the whole
closed interval, including at `τ`. -/
theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (velocityPath τ hτ hτT B G))
      (derivativePath τ hτ hτT B G t) (Icc (0 : ℝ) D.T) t := by
  apply join_hasDerivWithinAt D.T τ hτ.le hτT.le
    (pastVelocity τ hτ hτT B G) (futureVelocity τ hτ hτT B G)
    (velocity_match τ hτ hτT B G) (pastDerivative τ hτ hτT B G) (futureDerivative τ hτ hτT B G)
    (derivative_match τ hτ hτT B G) _ _ t
  · intro s
    have h := B.velocityPath_time (G.initial τ hτ hτT.le) s
    dsimp only [pastVelocity, pastDerivative]
    convert! h using 2
  · intro s
    have h := (G.tail τ hτ.le hτT).vectorField_time (forwardInitial τ hτ hτT B G) s
    dsimp only [futureVelocity, futureDerivative]
    convert! h using 2

end Euler.TransversePacketJoin
