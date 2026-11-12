/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Finite.FieldAlgebra
public import Euler.Packets.Profile.Regularity
public import Euler.Packets.Residual.Cancellation

/-! # The finite packet velocity as a cylinder field

The finite approximation `W^a = ∑ κ^p (A_p + B_p) + κ^{p+1} C_p` of (3.34)
is assembled grade by grade from the profiles. When every profile is
regular, each assembled grade and the whole finite sum are cylinder
fields, and the same holds for their time derivatives, computed as
one-sided derivatives on `[0, T]`. `velocityField_time` records that the
second field is the time derivative of the first, which is what the
residual equation needs.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.FiniteGrades

/-- The one-sided time derivative of a field on `[0, T]`, taken pointwise in
space and angle. -/
@[expose] def rawTimeDerivative (T : ℝ) (raw : VectorField) : VectorField := fun z ↦
  derivWithin (fun t ↦ raw (t, z.2)) (Icc (0 : ℝ) T) z.1

variable {P T : ℝ} [Fact (0 < P)]

/-- The raw time derivative of a field with a known time derivative field is
itself a cylinder field. -/
@[expose] def Field.timeDerivativeField {raw raw_t : VectorField} (G : Field P T raw) (hT : 0 < T)
    (H : Field P T raw_t) (ht : TimeDerivative hT.le G H) :
    Field P T (rawTimeDerivative T raw) :=
  H.congr (fun t x θ ↦ (G.raw_hasDerivWithinAt hT.le H ht t x θ).derivWithin
    ((uniqueDiffOn_Icc hT) _ t.property))

namespace ProfileRegularity

variable {N : ℕ} {a : ℕ → Profile} {support : Set ℝ^3}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))

/-- The assembled velocity grade `A_i + B_i + C_{i-1}` as a cylinder field.
-/
@[expose] def velocityGradeField (i : ℕ) : Field P T (assembledVelocity N a i) :=
  Field.assembleFamily N (fun j ↦ (a j).high+(a j).mean) (fun j ↦ (a j).corrector)
    (fun j hj ↦ (G j hj).high.add (G j hj).mean) (fun j hj ↦ (G j hj).corrector) i

/-- The raw time derivatives of the assembled velocity grades. -/
@[expose] def velocityTimeCoefficients : ℕ → VectorField :=
  assemble N (fun i ↦ rawTimeDerivative T ((a i).high+(a i).mean))
    (fun i ↦ rawTimeDerivative T (a i).corrector)

/-- The time derivative of each assembled velocity grade as a cylinder
field. -/
@[expose] def velocityGradeDerivativeField (i : ℕ) : Field P T
    (velocityTimeCoefficients (T := T) (N := N) (a := a) i) :=
  Field.assembleFamily N (fun j ↦ rawTimeDerivative T ((a j).high+(a j).mean))
    (fun j ↦ rawTimeDerivative T (a j).corrector)
    (fun j hj ↦ ((G j hj).high.add (G j hj).mean).timeDerivativeField hT
      ((G j hj).highDerivative.add (G j hj).meanDerivative)
      ((G j hj).high_time.add (G j hj).mean_time))
    (fun j hj ↦ (G j hj).corrector.timeDerivativeField hT (G j hj).correctorDerivative
      (G j hj).corrector_time) i

/-- Each assembled grade has the derivative grade as its time derivative. -/
private theorem velocityGrade_time (i : ℕ) :
    TimeDerivative hT.le (velocityGradeField hT G i) (velocityGradeDerivativeField hT G i) :=
  TimeDerivative.assembleFamily N _ _ _ _ _ _ _ _
    (fun j hj ↦ ((G j hj).high_time.add (G j hj).mean_time))
    (fun j hj ↦ (G j hj).corrector_time) i

/-- The finite packet velocity `∑ κ^i V_i` as a cylinder field. -/
@[expose] def velocityField (κ : ℝ) : Field P T (fieldSum (N+1) κ (assembledVelocity N a)) :=
  Field.evaluateFamily (N+1) κ _ (velocityGradeField hT G)

/-- The time derivative of the finite packet velocity as a cylinder field.
-/
@[expose] def velocityDerivativeField (κ : ℝ) :
    Field P T (fieldSum (N+1) κ (velocityTimeCoefficients (T := T) (N := N) (a := a))) :=
  Field.evaluateFamily (N+1) κ _ (velocityGradeDerivativeField hT G)

/-- The finite packet velocity has the derivative field as its time
derivative. -/
theorem velocityField_time (κ : ℝ) :
    TimeDerivative hT.le (velocityField hT G κ) (velocityDerivativeField hT G κ) :=
  TimeDerivative.evaluateFamily (N+1) κ _ _ _ _ (velocityGrade_time hT G)

end ProfileRegularity
end Euler.PacketCylinderField
