/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Corrector.Basic
import Euler.Analysis.Cylinder.Support.Local
public import Euler.Packets.Cylinder.Field.Basic

/-!
# Support and cylinder fields of the potential and corrector

The vector potential `Q_A` and the curl correction `C_A` of Lemma 3.2(b) vanish outside the
spatial support of the data, as the lemma requires. The velocity `A`, the corrector and their
time derivatives are then packaged as cylinder fields.

## Main definitions

* `Forcing.vectorField`, `Forcing.vectorDerivativeField`: `A` and `A_t` as cylinder fields.
* `Forcing.correctorField`, `Forcing.correctorDerivativeField`: `C_A` and its time derivative
  as cylinder fields.

## Main results

* `Forcing.potentialPath_supported`, `Forcing.correctorPath_supported`: `Q_A` and `C_A` are
  supported in the spatial support of the data.
* `Forcing.corrector_zero_outside`: the corrector vanishes outside that support.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Forcing

open Set Euler.LpCylinderPaths Euler.CylinderSmoothOrbit Euler.CylinderLocalSupport
  Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- At each time, the vector-potential path `Q_A` is supported in the spatial support of the
data. -/
theorem potentialPath_supported (t : Icc (0 : ℝ) D.T) :
    G.potentialPath I t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  Euler.CylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
    (G.fullVelocityPath I) D.potentialCoefficientPath (fun s ↦ (G.velocityPath I s).property) t

/-- At each time, the curl-corrector path `C_A` is supported in the spatial support of the data. -/
theorem correctorPath_supported (t : Icc (0 : ℝ) D.T) :
    G.correctorPath I t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  slowCurlPath_supported P D.support D.support_measurable (G.potentialPath I)
    (G.potentialPath_orbit I) D.FInv.field D.support_compact.isClosed
        (G.potentialPath_supported I) t

/-- The corrector field vanishes outside the spatial support of the data. -/
theorem corrector_zero_outside (t : ℝ) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    G.corrector I (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (G.correctorPath I)
      (G.correctorPath_orbit I)
    D.support_compact.isClosed (G.correctorPath_supported I) (D.clamp t) (x,(θ : AddCircle P)) hx

end Euler.TransversePacketProvider.Forcing

/-! ## Cylinder witnesses for the solution and corrector -/

namespace Euler.TransversePacketProvider.Forcing

open Set Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.CylinderSmoothOrbit
  Euler.LpCylinderPaths

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

/-- The velocity `A` as a cylinder field. -/
@[expose] def vectorField : Field P D.T (G.vector I) where
  path := G.fullVelocityPath I
  orbit := G.velocityPath_orbit I
  raw_eq t x θ := by
    change pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

/-- `A_t` as a cylinder field. -/
@[expose] def vectorDerivativeField : Field P D.T (G.vectorDerivative I) where
  path := G.fullDerivativePath I
  orbit := G.derivativePath_orbit I
  raw_eq t x θ := by
    change pointField P (G.fullDerivativePath I) (G.derivativePath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

/-- The velocity `A` as a cylinder field is differentiable in time on the closed interval, with
the matching derivative path. -/
theorem vectorField_time : TimeDerivative D.T_pos.le (G.vectorField I)
    (G.vectorDerivativeField I) :=
  G.fullVelocityPath_time I

/-- The curl correction `C_A` as a cylinder field. -/
@[expose] def correctorField : Field P D.T (G.corrector I) where
  path := G.correctorPath I
  orbit := G.correctorPath_orbit I
  raw_eq t x θ := by
    change pointField P (G.correctorPath I) (G.correctorPath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

/-- The time derivative of `C_A` as a cylinder field. -/
@[expose] def correctorDerivativeField : Field P D.T (G.correctorDerivative I) where
  path := G.correctorTimePath I
  orbit := G.correctorTimePath_orbit I
  raw_eq t x θ := by
    change pointField P (G.correctorTimePath I) (G.correctorTimePath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

end Euler.TransversePacketProvider.Forcing
