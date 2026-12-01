/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.ParticleInverse
import Euler.Analysis.Smooth.TimeField.Parity
import Euler.Analysis.Smooth.Flow.Geometry.Parity

/-!
# Central symmetry of a parent

A parent is centrally symmetric when its displacement is odd at every time, which `OddData` records.
Oddness passes to the velocity and acceleration, so the flow map is odd and fixes the origin, and
the frame, its time derivatives, the inverse frame, the strain and the curvature are even. These
even coefficients give the even data of the mean packet provider. The symmetry survives restriction
in time and composition with an odd child flow, and the particle inverse of a symmetric parent is
odd and fixes the origin. This is the oddness of the parents in §5.4 (i) of the paper, and the
parity argument at the end of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.6 and 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5, 10 and 17.1.
-/

public section

noncomputable section

namespace Euler.GraphInvariantFlow

open Set Euler.LiftedGradientSpace

/-- An odd lifted coefficient field gives an odd physical coefficient field. -/
private theorem physicalCoefficient_odd (k : ℝ) (m : ℝ^3) (T : ℝ)
    (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent) (ell : ℝ)
    (ho : ∀ t, Function.Odd (A.field t : LiftTangent → LiftTangent)) (t : Icc (0 : ℝ) T) :
    Function.Odd ((physicalCoefficient k m T A ell).field t : ℝ^3 → ℝ^3) := by
  intro x
  simp only [physicalCoefficient_apply,smul_neg,map_neg]
  rw [ho t (graphLinear k m (ell⁻¹ • x))]
  simp only [Prod.fst_neg,smul_neg]

end Euler.GraphInvariantFlow

namespace Euler.ParentPacketFrames

open Set ContinuousLinearMap Euler.GraphInvariantFlow Euler.SmoothBanachFlow
  Euler.TimeIntervalRestriction

/-- The displacement is odd at every time; its time derivatives inherit this symmetry. -/
@[expose] def OddData (A : Parent) : Prop :=
  ∀ t, Function.Odd (A.displacement.field t : ℝ^3 → ℝ^3)

namespace OddData

variable {A : Parent} (O : OddData A)

include O

/-- The velocity of an odd parent is odd. -/
theorem velocity_odd (t : Icc (0 : ℝ) A.T) : Function.Odd (A.velocity.field t : ℝ^3 → ℝ^3) :=
  A.displacement_time.odd A.T_pos O t

/-- The acceleration of an odd parent is odd. -/
private theorem acceleration_odd (t : Icc (0 : ℝ) A.T) :
    Function.Odd (A.acceleration.field t : ℝ^3 → ℝ^3) :=
  A.velocity_time.odd A.T_pos O.velocity_odd t

/-- The flow map of an odd parent is odd. -/
private theorem position_odd (t : Icc (0 : ℝ) A.T) : Function.Odd (A.position t) := by
  intro x
  change -x+A.displacement.field t (-x) = -(x+A.displacement.field t x)
  rw [O t x,neg_add]

/-- The flow map of an odd parent fixes the origin. -/
theorem position_zero (t : Icc (0 : ℝ) A.T) : A.position t 0=0 := by
  ext i
  have hi : Function.Odd (fun x : ℝ^3 ↦ (A.position t x) i) :=
    fun x ↦ congrArg (fun v : ℝ^3 ↦ v i) (O.position_odd t x)
  exact hi.map_zero

/-- The frame of an odd parent is even. -/
theorem frame_even (t : Icc (0 : ℝ) A.T) :
    Function.Even (A.frame.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) := by
  intro x
  rw [A.frame_apply,A.frame_apply,smul_neg,
    SmoothTimeField.fderiv_even_of_odd _ (A.displacement.smooth t) (O t) (A.ell • x)]

/-- The first time derivative of the frame is even. -/
private theorem first_even (t : Icc (0 : ℝ) A.T) :
    Function.Even (A.first.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) := by
  intro x
  rw [A.first_apply,A.first_apply,smul_neg,
    SmoothTimeField.fderiv_even_of_odd _ (A.velocity.smooth t) (O.velocity_odd t) (A.ell • x)]

/-- The second time derivative of the frame is even. -/
private theorem second_even (t : Icc (0 : ℝ) A.T) :
    Function.Even (A.second.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) := by
  intro x
  rw [A.second_apply,A.second_apply,smul_neg,
    SmoothTimeField.fderiv_even_of_odd _ (A.acceleration.smooth t) (O.acceleration_odd t)
        (A.ell • x)]

/-- The inverse frame is even. -/
private theorem inverse_even (t : Icc (0 : ℝ) A.T) :
    Function.Even (A.inverse.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) := by
  intro x
  rw [A.inverse_apply,A.inverse_apply,O.frame_even t x]

/-- The strain is even. -/
theorem strain_even (t : Icc (0 : ℝ) A.T) :
    Function.Even (A.strain.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) := by
  intro x
  rw [A.strain_apply,A.strain_apply,O.first_even t x,O.inverse_even t x]

/-- The curvature is even. -/
theorem curvature_even (t : Icc (0 : ℝ) A.T) :
    Function.Even (A.curvature.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) := by
  intro x
  rw [A.curvature_apply,A.curvature_apply,O.second_even t x,O.inverse_even t x]

/-- The initial strain is even. -/
private theorem initialStrain_even :
    Function.Even (A.initialStrain.field : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) := by
  intro x
  rw [A.initialStrain_apply,A.initialStrain_apply,O.first_even A.zeroTime x]

/-- An odd parent gives even data for its mean packet. -/
theorem evenData_meanData (H : LowBounds A) : Euler.MeanPacketProvider.EvenData (A.meanData H) where
  frame := O.frame_even
  frame_derivative := O.first_even
  curvature := O.curvature_even
  initial_strain := O.initialStrain_even
  strain := O.strain_even

/-- Restricting an odd parent in time keeps it odd. -/
theorem restrictTime (S : ℝ) (hS : 0 < S) (hST : S ≤ A.T) : OddData (A.restrictTime S hS hST) :=
  fun t ↦ O (initialInclusion A.T S hST t)

/-- Composing with an odd child flow preserves the parent's central symmetry. -/
theorem child {P : ℝ} [Fact (0 < P)] (G : Euler.PhysicalGraphFlowBounds.Data P A.T)
    (ho : ∀ t, Function.Odd
      (G.A.field t : Euler.LiftedGradientSpace.LiftTangent → Euler.LiftedGradientSpace.LiftTangent))
    (k : ℝ) (m : ℝ^3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1) :
    OddData (A.child G k m hgraph nextEll hnext hnext1) := by
  have hcover (t : Icc (0 : ℝ) A.T) :
      Function.Odd (G.coverDisplacementCoefficient.field t :
        Euler.LiftedGradientSpace.LiftTangent → Euler.LiftedGradientSpace.LiftTangent) := by
    intro z
    rw [G.coverDisplacementCoefficient_apply,G.coverDisplacementCoefficient_apply,
      Euler.SmoothBanachFlow.forward_odd A.T G.time_nonneg G.A ho t]
    abel
  have hd (t : Icc (0 : ℝ) A.T) :
      Function.Odd ((G.physicalDisplacementCoefficient k m A.ell).field t : ℝ^3 → ℝ^3) :=
    physicalCoefficient_odd k m A.T G.coverDisplacementCoefficient A.ell hcover t
  intro t x
  change A.displacement.field t (-x+(G.physicalDisplacementCoefficient k m A.ell).field t (-x))+
    (G.physicalDisplacementCoefficient k m A.ell).field t (-x) =
      -(A.displacement.field t (x+(G.physicalDisplacementCoefficient k m A.ell).field t x)+
        (G.physicalDisplacementCoefficient k m A.ell).field t x)
  rw [hd t x,← neg_add,O t (x+(G.physicalDisplacementCoefficient k m A.ell).field t x),neg_add]

end OddData

namespace ParticleInverse

variable {A : Parent} (I : ParticleInverse A) (O : OddData A)

include O

/-- The particle inverse of an odd parent is odd. -/
private theorem field_odd (t : Icc (0 : ℝ) A.T) : Function.Odd (I.field t) := by
  intro x
  have h := I.left_inverse t (-I.field t x)
  rw [O.position_odd t (I.field t x),I.right_inverse] at h
  exact h

/-- The particle inverse of an odd parent fixes the origin. -/
theorem field_zero (t : Icc (0 : ℝ) A.T) : I.field t 0=0 := by
  ext i
  have hi : Function.Odd (fun x : ℝ^3 ↦ I.field t x i) :=
    fun x ↦ congrArg (fun v : ℝ^3 ↦ v i) (I.field_odd O t x)
  exact hi.map_zero

end ParticleInverse
end Euler.ParentPacketFrames
