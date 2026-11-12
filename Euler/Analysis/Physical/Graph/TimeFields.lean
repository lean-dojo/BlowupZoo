/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Physical.Graph.FlowBounds
public import Euler.Analysis.Smooth.Flow.Deformation.Basic

/-!
# Time-field coefficients of the graph flow

The displacement, material velocity and material acceleration of the flow of the lifted velocity `A`
are continuous paths of bounded smooth coefficients on the cover. The velocity is the time
derivative of the displacement and the acceleration that of the velocity; no sup bound on `A₁`
beyond `Data` is needed. Their physical coefficients, obtained by restriction to the graph and
dilation, have the same time derivative relations and agree pointwise with the L² fields of
`Euler.Analysis.Physical.Graph.FlowBounds`. These are the label fields that
`Euler.Packets.Child.Physical.Parent` composes with the parent.

## Main definitions

* `coverDisplacementCoefficient`: the flow displacement `x ↦ Φ(t,x) − x` on the cover
* `coverVelocityCoefficient`: the material velocity `A(t, Φ(t,x))` on the cover
* `coverAccelerationCoefficient`: the material acceleration on the cover
* `physicalDisplacementCoefficient`: the physical displacement coefficient: the cover displacement
  restricted to the graph and dilated by `ℓ`
* `physicalVelocityCoefficient`: the physical velocity coefficient
* `physicalAccelerationCoefficient`: the physical acceleration coefficient

## Main results

* `coverDisplacementCoefficient_time`: the material velocity is the time derivative of the flow
  displacement
* `coverVelocityCoefficient_time`: the material acceleration is the time derivative of the material
  velocity
* `physicalDisplacementCoefficient_time`: the physical velocity coefficient is the time derivative
  of the physical displacement coefficient
* `physicalVelocityCoefficient_time`: the physical acceleration coefficient is the time derivative
  of the physical velocity coefficient
* `physicalDisplacementCoefficient_eq`: the physical displacement coefficient agrees with the L²
  displacement field
* `physicalVelocityCoefficient_eq`: the physical velocity coefficient agrees with the L² velocity
  field
* `physicalAccelerationCoefficient_eq`: the physical acceleration coefficient agrees with the L²
  acceleration field

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.PhysicalGraphFlowBounds.Data

open Set Euler.LiftedGradientSpace Euler.SmoothBanachFlow Euler.GraphInvariantFlow
  Euler.VolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P T)

/-- The flow displacement `x ↦ Φ(t,x) − x` on the cover. -/
@[expose]
def coverDisplacementCoefficient : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  displacementCoefficient T G.time_nonneg G.A G.B G.R G.B_nonneg G.R_pos G.small G.sup_bound

/-- The material velocity `A(t, Φ(t,x))` on the cover. -/
@[expose] def coverVelocityCoefficient : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  G.A.compDisplacement G.coverDisplacementCoefficient

/-- The material acceleration on the cover. -/
def coverAccelerationCoefficient : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  accelerationCoefficient T G.time_nonneg G.A G.B G.R G.B_nonneg G.R_pos G.small G.sup_bound G.A₁

/-- The cover displacement at `(t, x)` is `Φ(t, x) - x`. -/
@[simp] theorem coverDisplacementCoefficient_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.coverDisplacementCoefficient.field t x = (flowData T G.time_nonneg G.A).forward t x-x := by
  rfl

@[simp] private theorem coverVelocityCoefficient_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.coverVelocityCoefficient.field t x = velocityFamily T G.time_nonneg G.A x t := by
  change G.A.field t (x+G.coverDisplacementCoefficient.field t x) = _
  rw [G.coverDisplacementCoefficient_apply]
  have he : x+((flowData T G.time_nonneg G.A).forward t x-x) =
      (flowData T G.time_nonneg G.A).forward t x := by abel
  rw [he]
  rfl

@[simp] private theorem coverAccelerationCoefficient_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.coverAccelerationCoefficient.field t x = accelerationFamily T G.time_nonneg G.A G.A₁ x t :=
  accelerationCoefficient_apply T G.time_nonneg G.A G.B G.R G.B_nonneg G.R_pos G.small G.sup_bound
      G.A₁ t x

/-- The material velocity is the time derivative of the flow displacement. -/
private theorem coverDisplacementCoefficient_time : SmoothTimeField.TimeDerivative T G.time_nonneg
    G.coverDisplacementCoefficient G.coverVelocityCoefficient := by
  intro t x
  have he : (fun s ↦ G.coverDisplacementCoefficient.realField T G.time_nonneg s x) =
      extendPath T G.time_nonneg (displacementFamily T G.time_nonneg G.A x) := rfl
  rw [he,G.coverVelocityCoefficient_apply]
  exact displacementFamily_time_derivative T G.time_nonneg G.A x t

/-- The material acceleration is the time derivative of the material velocity. -/
private theorem coverVelocityCoefficient_time : SmoothTimeField.TimeDerivative T G.time_nonneg
    G.coverVelocityCoefficient G.coverAccelerationCoefficient := by
  intro t x
  have he : (fun s ↦ G.coverVelocityCoefficient.realField T G.time_nonneg s x) =
      extendPath T G.time_nonneg (velocityFamily T G.time_nonneg G.A x) := by
    funext s
    exact G.coverVelocityCoefficient_apply (projIcc 0 T G.time_nonneg s) x
  rw [he,G.coverAccelerationCoefficient_apply]
  exact velocityFamily_time_derivative T G.time_nonneg G.A G.A₁ G.time_derivative x t

/-- The physical displacement coefficient: the cover displacement restricted to the graph and
dilated by `ℓ`. -/
@[expose] def physicalDisplacementCoefficient (k : ℝ) (m : ℝ^3) (ell : ℝ) :
    SmoothTimeField (Icc (0 : ℝ) T) (ℝ^3) (ℝ^3) :=
  physicalCoefficient k m T G.coverDisplacementCoefficient ell

/-- The physical velocity coefficient. -/
@[expose] def physicalVelocityCoefficient (k : ℝ) (m : ℝ^3) (ell : ℝ) :
    SmoothTimeField (Icc (0 : ℝ) T) (ℝ^3) (ℝ^3) :=
  physicalCoefficient k m T G.coverVelocityCoefficient ell

/-- The physical acceleration coefficient. -/
@[expose] def physicalAccelerationCoefficient (k : ℝ) (m : ℝ^3) (ell : ℝ) :
    SmoothTimeField (Icc (0 : ℝ) T) (ℝ^3) (ℝ^3) :=
  physicalCoefficient k m T G.coverAccelerationCoefficient ell

/-- The physical velocity coefficient is the time derivative of the physical displacement
coefficient. -/
theorem physicalDisplacementCoefficient_time (k : ℝ) (m : ℝ^3) (ell : ℝ) :
    SmoothTimeField.TimeDerivative T G.time_nonneg
      (G.physicalDisplacementCoefficient k m ell) (G.physicalVelocityCoefficient k m ell) :=
  physicalCoefficient_timeDerivative k m T G.time_nonneg
    G.coverDisplacementCoefficient G.coverVelocityCoefficient ell
        G.coverDisplacementCoefficient_time

/-- The physical acceleration coefficient is the time derivative of the physical velocity
coefficient. -/
theorem physicalVelocityCoefficient_time (k : ℝ) (m : ℝ^3) (ell : ℝ) :
    SmoothTimeField.TimeDerivative T G.time_nonneg
      (G.physicalVelocityCoefficient k m ell) (G.physicalAccelerationCoefficient k m ell) :=
  physicalCoefficient_timeDerivative k m T G.time_nonneg
    G.coverVelocityCoefficient G.coverAccelerationCoefficient ell G.coverVelocityCoefficient_time

/-- The physical displacement coefficient agrees with the L² displacement field. -/
theorem physicalDisplacementCoefficient_eq (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G.physicalDisplacementCoefficient k m ell).field t x =
    (G.displacementField k m ell hell t).field x := by
  rw [physicalDisplacementCoefficient, physicalCoefficient_apply,
      G.coverDisplacementCoefficient_apply]
  change ell • ((flowData T G.time_nonneg G.A).forward t _ - _).1 =
    ell • (displacement T G.time_nonneg G.A t _).1
  rw [displacement_eq]
  simp only [graphLinear_apply,Euler.GraphPullback.graphMap_apply]

/-- The physical velocity coefficient agrees with the L² velocity field. -/
theorem physicalVelocityCoefficient_eq (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G.physicalVelocityCoefficient k m ell).field t x =
    (G.velocityField k m ell hell t).field x := by
  rw [physicalVelocityCoefficient,physicalCoefficient_apply,G.coverVelocityCoefficient_apply]
  rfl

/-- The physical acceleration coefficient agrees with the L² acceleration field. -/
theorem physicalAccelerationCoefficient_eq (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G.physicalAccelerationCoefficient k m ell).field t x =
    (G.accelerationFieldL2 k m ell hell t).field x := by
  rw [physicalAccelerationCoefficient, physicalCoefficient_apply,
      G.coverAccelerationCoefficient_apply]
  rw [accelerationFamily_apply]
  rfl

end Euler.PhysicalGraphFlowBounds.Data
