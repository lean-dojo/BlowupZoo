/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Time.SmoothTimeField
import Euler.Packets.Field.Bounds.TensorBounds
public import Euler.Analysis.Smooth.TimeField.Algebra
public import Euler.Correction.AllOrder.SmoothTimeField
public import Euler.Correction.AllOrder.Drift.FieldDecomposition
public import Euler.Analysis.Cylinder.Lifted.Smooth.TimeField
import Euler.Analysis.Cylinder.Cover.Descent.Measure

/-!
# The lifted transport coefficient

The correction of §3.6 is solved on `R³_y × T_θ` for the lifted velocity `z = κ⁻¹F⁻¹W` of
(3.42), whose transport coefficient is `b = (κz, m₀·z)`. The first section turns a finite packet
field with word bounds into a smooth time field on the covering space. The word bounds become
uniform jet bounds, after one fixed change of coordinates. The second section adds the
correction to the approximation and lifts the result in the directions `(κeᵢ, m₀ᵢ)`. The lifted
coefficient equals the corrected field, has the expected time derivative, is periodic in `θ` and
has zero trace of its derivative, so it is divergence free.

## Main definitions

* `Euler.PacketCylinderField.Field.toSmoothTimeField`: a packet field as a smooth time field on
  the covering space.
* `Euler.AllOrderDriftCorrection.Budget.packetCoefficient`: the corrected packet velocity.
* `Euler.AllOrderDriftCorrection.Budget.liftedPacketCoefficient`: the lifted transport
  coefficient `(κz, m₀·z)`.
* `Euler.AllOrderDriftCorrection.Budget.liftedPacketDerivativeCoefficient`: its time derivative.

## Main results

* `Euler.PacketCylinderField.Field.WordBound.toSmoothTimeField_jet_bound`: word bounds give
  Gevrey bounds on the jets.
* `Euler.AllOrderDriftCorrection.Budget.liftedPacketCoefficient_timeDerivative`,
  `Euler.AllOrderDriftCorrection.Budget.liftedPacketCoefficient_periodic`,
  `Euler.AllOrderDriftCorrection.Budget.liftedPacketCoefficient_trace`: the lifted coefficient
  has the expected time derivative, is periodic and is divergence free.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

/-! Finite packet fields as bounded smooth cover coefficients. Their word bounds give uniform
tensor-jet bounds, with one fixed coordinate radius conversion. -/

noncomputable section


namespace Euler.PacketCylinderField.Field

open Set Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit Euler.CylinderSmoothTimeField
  Euler.CylinderCoordinates Euler.CylinderSobolevSpace Euler.PacketProfileRecursion Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- A packet field as a smooth time field on the covering space. -/
@[expose]
def toSmoothTimeField (G : Field P T raw) : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent ℝ^3 :=
  ofPath P G.path G.orbit

/-- The smooth time field of a packet field evaluates to the raw field. -/
theorem toSmoothTimeField_apply (G : Field P T raw) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.toSmoothTimeField.field t x = raw (t, x) := (G.raw_eq t x.1 x.2).symm

/-- Time derivatives of packet fields pass to their smooth time fields. -/
private theorem toSmoothTimeField_timeDerivative (G : Field P T raw) (H : Field P T raw_t)
    (hT : 0 ≤ T) (hd : TimeDerivative hT G H) :
    SmoothTimeField.TimeDerivative T hT G.toSmoothTimeField H.toSmoothTimeField := by
  intro t x
  exact pointField_hasDerivWithinAt P T hT G.path H.path G.orbit H.orbit hd t (coveringMap P x)

/-- Composing with a fixed linear map commutes with taking the smooth time field, jet by jet. -/
theorem toSmoothTimeField_map_jet (G : Field P T raw) (L : ℝ^3 →L[ℝ] ℝ^3) (n : ℕ) :
    (G.map L).toSmoothTimeField.jet n = (G.toSmoothTimeField.map L).jet n := by
  apply SmoothTimeField.jet_eq_of_field_eq
  intro t x
  rw [(G.map L).toSmoothTimeField_apply, SmoothTimeField.map_apply, G.toSmoothTimeField_apply]

/-- A word bound with at least three Sobolev derivatives gives Gevrey bounds on the jets of the
smooth time field, through the Sobolev embedding and the coordinate change. -/
theorem WordBound.toSmoothTimeField_jet_bound {G : Field P T raw} {q : ℕ} {R A : ℝ}
    (hG : G.WordBound q R A 0) (hq : 3 ≤ q) (n : ℕ) :
    letI : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
    ‖G.toSmoothTimeField.jet n‖ ≤ (sobolevEmbeddingConstant P 3*A) *
      (‖coordinateEquiv.symm.toContinuousLinearMap‖*R)^n * (n.factorial : ℝ)^2 := by
  have hS := sobolevEmbeddingConstant_nonneg P 3
  have hA : 0 ≤ A := by
    simpa [majorant] using (Euler.ParameterWordGevrey.block_nonneg _ _ _ 0 0).trans (hG 0)
  have hC : 0 ≤ sobolevEmbeddingConstant P 3*A *
      (‖coordinateEquiv.symm.toContinuousLinearMap‖*R)^n * (n.factorial : ℝ)^2 := by
    rcases hA.eq_or_lt with rfl | hA
    · simp
    have hR : 0 ≤ R := by
      refine nonneg_of_mul_nonneg_right ?_ hA
      simpa [majorant] using (Euler.ParameterWordGevrey.block_nonneg _ _ _ 1 0).trans (hG 1)
    positivity
  apply ofPath_jet_norm_le P G.path G.orbit n _ hC
  intro t x
  have he : (fun y ↦ pointField P G.path G.orbit t (coveringMap P y)) =
      fun y ↦ raw (t, y) := funext (fun y ↦ (G.raw_eq t y.1 y.2).symm)
  rw [he]
  apply (hG.raw_tensor_le hq t n x).trans_eq
  simp only [majorant, Nat.add_zero, mul_pow]
  ring

end Euler.PacketCylinderField.Field

end

end

section

/-! Smooth four-dimensional coefficients of the corrected packet. The lifted field equals the
corrected velocity, has the expected time derivative, is periodic, and has zero divergence. -/

noncomputable section


namespace Euler.AllOrderDriftCorrection

open Set MeasureTheory Euler.AllOrderCorrectionData Euler.LiftedGradientSpace
  Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.CylinderSmoothOrbit
  Euler.LiftedSmoothTimeField Euler.LiftedTransportTrace Euler.MetricTransport
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A) {raw raw_t : VectorField}

/-- The corrected packet velocity: the approximation plus the correction coefficient. -/
@[expose] def Budget.packetCoefficient (G : Field P T raw) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent ℝ^3 :=
  G.toSmoothTimeField.add (B.correctionCoefficient P)

/-- The time derivative of the corrected packet velocity. -/
@[expose] def Budget.packetDerivativeCoefficient (H : Field P T raw_t) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent ℝ^3 :=
  H.toSmoothTimeField.add (B.correctionDerivativeCoefficient P)

/-- The lifted transport coefficient `(κz, m₀·z)` of the corrected packet velocity. -/
@[expose] def Budget.liftedPacketCoefficient (G : Field P T raw) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  lift (B.packetCoefficient P G) A.κ A.direction

/-- The time derivative of the lifted transport coefficient. -/
@[expose] def Budget.liftedPacketDerivativeCoefficient (H : Field P T raw_t) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  lift (B.packetDerivativeCoefficient P H) A.κ A.direction

/-- The corrected packet velocity is the point field of the corrected field tower. -/
theorem Budget.packetCoefficient_eq_corrected (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    (B.packetCoefficient P G).field t x =
    (B.correctedFieldTower P).pointField t (coveringMap P x) := by
  rw [B.correctedFieldTower_eq P, FieldTower.add_pointField, hG]
  change G.toSmoothTimeField.field t x + (B.fieldTower P).pointField t (coveringMap P x) = _
  rw [G.toSmoothTimeField_apply]
  change raw (t, x) + (B.fieldTower P).pointField t (coveringMap P x) =
    G.toFieldTower.pointField t (x.1, (x.2 : AddCircle P)) +
      (B.fieldTower P).pointField t (coveringMap P x)
  rw [G.toFieldTower_pointField_raw]

/-- The lifted coefficient is the transport direction of the corrected point field. -/
theorem Budget.liftedPacketCoefficient_eq_corrected (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    (B.liftedPacketCoefficient P G).field t x =
      transportDirection A.κ A.direction
          ((B.correctedFieldTower P).pointField t (coveringMap P x)) := by
  change transportDirection A.κ A.direction ((B.packetCoefficient P G).field t x) = _
  rw [B.packetCoefficient_eq_corrected P G hG]

/-- The packet derivative coefficient is the time derivative of the packet coefficient. -/
theorem Budget.packetCoefficient_timeDerivative (G : Field P T raw) (H : Field P T raw_t)
    (h : TimeDerivative hT.le G H) :
    SmoothTimeField.TimeDerivative T hT.le (B.packetCoefficient P G)
      (B.packetDerivativeCoefficient P H) :=
  (G.toSmoothTimeField_timeDerivative H hT.le h).add (B.correctionCoefficient_timeDerivative P)

/-- The lifted derivative coefficient is the time derivative of the lifted coefficient. -/
theorem Budget.liftedPacketCoefficient_timeDerivative (G : Field P T raw) (H : Field P T raw_t)
    (h : TimeDerivative hT.le G H) :
    SmoothTimeField.TimeDerivative T hT.le (B.liftedPacketCoefficient P G)
      (B.liftedPacketDerivativeCoefficient P H) :=
  (B.packetCoefficient_timeDerivative P G H h).map (transportLinear A.κ A.direction)

/-- The lifted coefficient is periodic in the angle with the period `P`. -/
theorem Budget.liftedPacketCoefficient_periodic (G : Field P T raw)
    (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    (B.liftedPacketCoefficient P G).field t (x.1, (c : ℝ)+x.2) =
      (B.liftedPacketCoefficient P G).field t x := by
  have hc : coveringMap P (x.1, (c : ℝ)+x.2) = coveringMap P x :=
    Euler.CylinderMeasureDescent.coveringMap_deck P c x
  change transportDirection A.κ A.direction
    (Euler.CylinderSmoothOrbit.pointField P G.path G.orbit t (coveringMap P (x.1, (c : ℝ)+x.2)) +
      (B.fieldTower P).pointField t (coveringMap P (x.1, (c : ℝ)+x.2))) = _
  rw [hc]
  rfl

/-- The lifted coefficient has zero divergence: the trace of its spatial derivative vanishes. -/
theorem Budget.liftedPacketCoefficient_trace (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    LinearMap.trace ℝ LiftTangent
      (fderiv ℝ ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) x).toLinearMap
          = 0 := by
  have he : ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) =
      coverVelocity P A.κ A.direction ((B.correctedFieldTower P).pointField t) :=
    funext (B.liftedPacketCoefficient_eq_corrected P G hG t)
  rw [he]
  exact coverVelocity_trace_zero P A.κ A.direction ((B.correctedFieldTower P).pointField t)
    ((B.correctedFieldTower P).field t) (B.correctedFieldTower_divergence P t)
    ((B.correctedFieldTower P).pointField_ae t) ((B.correctedFieldTower P).pointField_smooth t) x

end Euler.AllOrderDriftCorrection

end

end
