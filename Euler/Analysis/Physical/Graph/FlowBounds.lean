/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod

public import Euler.Analysis.Physical.Graph.Gevrey
public import Euler.Analysis.Smooth.Flow.Geometry.PhysicalGraph
import Euler.Analysis.Smooth.Cylinder.AccelerationComposition

/-!
# Gevrey bounds for the physical graph flow

`Data P T` is a lifted velocity `A` on `[0,T]`, periodic in the angle and divergence free, with time
derivative `A₁`, sup jet bounds `B Rⁿ (n!)²` with `B R T ≤ 1/8`, and L² jet bounds on one period for
`A` and `A₁`. The flow of `A` then has displacement, material velocity and material acceleration
with L² jet bounds on one period, with the radius enlarged to `flowRadius`. Passing to physical
fields as in `Euler.PhysicalGraphGevrey` gives the three smooth L² fields `displacementField`,
`velocityField` and `accelerationFieldL2` with explicit Gevrey bounds. Under the graph constraint
the first two are the displacement and velocity of the flow of the physical coefficient. The bounds
use only `A` and `A₁`, not any regularity of the flow.

## Main definitions

* `Data.velocityRadius`: the radius `flowRadius B R T S` of the flow displacement and velocity
* `Data.accelerationRadius`: the radius `flowRadius B R T (4R + S + S₁)` of the flow acceleration
* `Data.accelerationAmplitude`: the amplitude `C₁ + 3BRC` of the flow acceleration
* `Data.displacementField`: the physical displacement field of the graph flow at time `t`
* `Data.velocityField`: the physical velocity field of the graph flow at time `t`
* `Data.accelerationFieldL2`: the physical acceleration field of the graph flow at time `t`

## Main results

* `Data.velocity_periodic`: the material velocity is periodic in the angle
* `Data.velocity_smooth`: the material velocity is smooth
* `Data.acceleration_cylinder_bound`: the material acceleration has L² jets on one period bounded by
  `accelerationAmplitude·accelerationRadiusⁿ (n!)²`
* `Data.displacementField_bound`: for `ℓ ≤ 1`, the physical displacement has jet bound with
  amplitude `√(2/P + 2P)·T C·(1 + velocityRadius)` and radius `ℓ⁻¹·4·velocityRadius·(1 + |k|‖m‖)`
* `Data.velocityField_bound`: for `ℓ ≤ 1`, the physical velocity has jet bound with amplitude
  `√(2/P + 2P)·C·(1 + velocityRadius)` and radius `ℓ⁻¹·4·velocityRadius·(1 + |k|‖m‖)`
* `Data.accelerationField_bound`: for `ℓ ≤ 1`, the physical acceleration has jet bound with
  amplitude `√(2/P + 2P)·accelerationAmplitude·(1 + accelerationRadius)` and radius
  `ℓ⁻¹·4·accelerationRadius·(1 + |k|‖m‖)`
* `Data.displacementField_eq`: under the graph constraint, the physical displacement is the
  displacement of the flow of the physical coefficient
* `Data.velocityField_eq`: under the graph constraint, the physical velocity is the material
  velocity of the flow of the physical coefficient

## Implementation notes

The `private local instance` declarations fix the normed structure on the bounded jet spaces to
speed up elaboration.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.PhysicalGraphFlowBounds

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderCoverDescent
  Euler.SmoothBanachFlow Euler.SmoothFlowGevrey Euler.GraphInvariantFlow
  EulerLpTranslation EulerLpTranslation.SmoothL2Field Euler.PhysicalGraphGevrey
  Euler.CylinderGraphGevrey
open scoped ContDiff BoundedContinuousFunction

private local instance (n : ℕ) :
    NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) :
    NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance

/-- A lifted velocity for the physical graph flow: `A` and its time derivative `A₁` on `[0,T]`,
periodic in the angle with period `P`, divergence free, with sup jet bounds
`‖Aⁿ‖ ≤ B Rⁿ (n!)²`, the smallness `B R T ≤ 1/8`, and L² jet bounds `C Sⁿ (n!)²` for `A` and
`C₁ S₁ⁿ (n!)²` for `A₁` on one period. -/
structure Data (P T : ℝ) [Fact (0 < P)] where
  /-- The horizon is nonnegative. -/
  time_nonneg : 0 ≤ T
  /-- The lifted velocity on the cover, on `[0,T]`. -/
  A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent
  /-- The time derivative of the lifted velocity. -/
  A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent
  /-- `A₁` is the time derivative of `A`. -/
  time_derivative : SmoothTimeField.TimeDerivative T time_nonneg A A₁
  /-- The lifted velocity is `P`-periodic in the angle. -/
  periodic : ∀ (c : AddSubgroup.zmultiples P) t z, A.field t (z.1, (c : ℝ) + z.2) = A.field t z
  /-- The time derivative is `P`-periodic in the angle. -/
  periodic_time : ∀ (c : AddSubgroup.zmultiples P) t z,
    A₁.field t (z.1, (c : ℝ) + z.2) = A₁.field t z
  /-- The lifted velocity is divergence free. -/
  divergence : ∀ t z,
    LinearMap.trace ℝ LiftTangent
      (fderiv ℝ (A.field t : LiftTangent → LiftTangent) z).toLinearMap = 0
  /-- The amplitude of the Gevrey sup bound on `A`. -/
  B : ℝ
  /-- The radius of the Gevrey sup bound on `A`. -/
  R : ℝ
  /-- The amplitude of the L² jet bound on `A`. -/
  C : ℝ
  /-- The radius of the L² jet bound on `A`. -/
  S : ℝ
  /-- The amplitude of the L² jet bound on `A₁`. -/
  C₁ : ℝ
  /-- The radius of the L² jet bound on `A₁`. -/
  S₁ : ℝ
  /-- The sup amplitude is nonnegative. -/
  B_nonneg : 0 ≤ B
  /-- The sup radius is positive. -/
  R_pos : 0 < R
  /-- The L² amplitude of `A` is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The L² radius of `A` is nonnegative. -/
  S_nonneg : 0 ≤ S
  /-- The L² amplitude of `A₁` is nonnegative. -/
  C₁_nonneg : 0 ≤ C₁
  /-- The L² radius of `A₁` is nonnegative. -/
  S₁_nonneg : 0 ≤ S₁
  /-- The short-time condition `B R T ≤ 1/8`. -/
  small : B * R * T ≤ 1 / 8
  /-- The Gevrey sup bound `‖Aⁿ‖ ≤ B Rⁿ (n!)²`. -/
  sup_bound : ∀ n,
    letI : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) :=
      inferInstance
    ‖A.jet n‖ ≤ B * R ^ n * (n.factorial : ℝ) ^ 2
  /-- The jets of `A` are square integrable on one period. -/
  integrable : ∀ t n,
    MemLp (fun q ↦ jetSeries P (A.field t : LiftTangent → LiftTangent) q n) 2 (liftMeasure P)
  /-- The L² jet bound `C Sⁿ (n!)²` on `A` over one period. -/
  lp_bound : ∀ t n,
    (eLpNorm (fun q ↦ jetSeries P (A.field t : LiftTangent → LiftTangent) q n) 2
      (liftMeasure P)).toReal ≤
      C * S ^ n * (n.factorial : ℝ) ^ 2
  /-- The jets of `A₁` are square integrable on one period. -/
  integrable_time : ∀ t n,
    MemLp (fun q ↦ jetSeries P (A₁.field t : LiftTangent → LiftTangent) q n) 2 (liftMeasure P)
  /-- The L² jet bound `C₁ S₁ⁿ (n!)²` on `A₁` over one period. -/
  lp_bound_time : ∀ t n,
    (eLpNorm (fun q ↦ jetSeries P (A₁.field t : LiftTangent → LiftTangent) q n) 2
      (liftMeasure P)).toReal ≤
      C₁ * S₁ ^ n * (n.factorial : ℝ) ^ 2

namespace Data

variable {P T : ℝ} [Fact (0 < P)] (G : Data P T)

/-- The radius `flowRadius B R T S` of the flow displacement and velocity. -/
@[expose] def velocityRadius : ℝ := flowRadius G.B G.R T G.S
/-- The radius `flowRadius B R T (4R + S + S₁)` of the flow acceleration. -/
@[expose] def accelerationRadius : ℝ := flowRadius G.B G.R T (4*G.R+G.S+G.S₁)
/-- The amplitude `C₁ + 3BRC` of the flow acceleration. -/
@[expose] def accelerationAmplitude : ℝ := G.C₁+3*G.B*G.R*G.C

/-- The radius `flowRadius B R T S` of the flow displacement and velocity is nonnegative. -/
theorem velocityRadius_nonneg : 0 ≤ G.velocityRadius :=
  flowRadius_nonneg G.B_nonneg G.R_pos.le G.time_nonneg G.S_nonneg

/-- The radius `flowRadius B R T (4R + S + S₁)` of the flow acceleration is nonnegative. -/
theorem accelerationRadius_nonneg : 0 ≤ G.accelerationRadius :=
  flowRadius_nonneg G.B_nonneg G.R_pos.le G.time_nonneg
    (by linarith [G.R_pos, G.S_nonneg, G.S₁_nonneg])

/-- The amplitude `C₁ + 3BRC` of the flow acceleration is nonnegative. -/
theorem accelerationAmplitude_nonneg : 0 ≤ G.accelerationAmplitude := by
  have := G.B_nonneg
  have := G.R_pos
  have := G.C_nonneg
  have := G.C₁_nonneg
  unfold accelerationAmplitude
  positivity

/-- The flow displacement has L² jets on one period bounded by `T C·velocityRadiusⁿ (n!)²`. -/
private theorem displacement_cylinder_bound (t : Icc (0 : ℝ) T) (n : ℕ) :
    MemLp (fun q ↦ jetSeries P (displacement T G.time_nonneg G.A t) q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q ↦ jetSeries P (displacement T G.time_nonneg G.A t) q n)
        2 (liftMeasure P)).toReal ≤ (T*G.C)*G.velocityRadius^n*(n.factorial : ℝ)^2 := by
  obtain ⟨hi,hn⟩ := Euler.SmoothCylinderFlow.displacementJet_memLp_and_bound
    P T G.time_nonneg G.A G.periodic G.divergence G.B G.R G.C G.S
    G.B_nonneg G.R_pos G.C_nonneg G.S_nonneg G.small G.sup_bound n
    (fun s j _ ↦ G.integrable s j) (fun s j _ ↦ G.lp_bound s j) t
  refine ⟨hi,hn.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t.property.2 G.C_nonneg)
      (pow_nonneg G.velocityRadius_nonneg n)) (sq_nonneg _)

/-- The material velocity is periodic in the angle. -/
theorem velocity_periodic (t : Icc (0 : ℝ) T) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    materialVelocity T G.time_nonneg G.A t (z.1,(c : ℝ)+z.2)=
      materialVelocity T G.time_nonneg G.A t z :=
  comp_deck P (G.A.field t : LiftTangent → LiftTangent) (fun d y ↦ G.periodic d t y)
    ((flowData T G.time_nonneg G.A).forward t)
    (Euler.CylinderPeriodicFlow.flow_deck P (flowData T G.time_nonneg G.A)
      (Euler.SmoothCylinderFlow.velocity_deck P T G.time_nonneg G.A G.periodic) 0 t) c z

/-- The material velocity is smooth. -/
theorem velocity_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (materialVelocity T G.time_nonneg G.A t) :=
  (G.A.smooth t).comp (forward_contDiff T G.time_nonneg G.A t)

/-- The material velocity has L² jets on one period bounded by `C·velocityRadiusⁿ (n!)²`. -/
private theorem velocity_cylinder_bound (t : Icc (0 : ℝ) T) (n : ℕ) :
    MemLp (fun q ↦ jetSeries P (materialVelocity T G.time_nonneg G.A t) q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q ↦ jetSeries P (materialVelocity T G.time_nonneg G.A t) q n)
        2 (liftMeasure P)).toReal ≤ G.C*G.velocityRadius^n*(n.factorial : ℝ)^2 :=
  Euler.SmoothCylinderFlow.composeJet_memLp_and_bound P T G.time_nonneg G.A G.periodic G.divergence
    (G.A.field t) (G.A.smooth t) (fun c z ↦ G.periodic c t z) G.B G.R G.C G.S
    G.B_nonneg G.R_pos G.small G.sup_bound n
    (fun j _ ↦ G.integrable t j) (fun j _ ↦ G.lp_bound t j) t

/-- The material acceleration is periodic in the angle. -/
theorem acceleration_periodic (t : Icc (0 : ℝ) T) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    materialAcceleration T G.time_nonneg G.A G.A₁ t (z.1,(c : ℝ)+z.2)=
      materialAcceleration T G.time_nonneg G.A G.A₁ t z :=
  comp_deck P (accelerationField T G.A G.A₁ t)
    (Euler.SmoothCylinderFlow.accelerationField_deck P T G.A G.A₁ G.periodic G.periodic_time t)
    ((flowData T G.time_nonneg G.A).forward t)
    (Euler.CylinderPeriodicFlow.flow_deck P (flowData T G.time_nonneg G.A)
      (Euler.SmoothCylinderFlow.velocity_deck P T G.time_nonneg G.A G.periodic) 0 t) c z

/-- The material acceleration is smooth. -/
theorem acceleration_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (materialAcceleration T G.time_nonneg G.A G.A₁ t) :=
  (accelerationField_contDiff T G.A G.A₁ t).comp (forward_contDiff T G.time_nonneg G.A t)

/-- The material acceleration has L² jets on one period bounded by
`accelerationAmplitude·accelerationRadiusⁿ (n!)²`. -/
private theorem acceleration_cylinder_bound (t : Icc (0 : ℝ) T) (n : ℕ) :
    MemLp (fun q ↦ jetSeries P (materialAcceleration T G.time_nonneg G.A G.A₁ t) q n)
      2 (liftMeasure P) ∧
      (eLpNorm (fun q ↦ jetSeries P (materialAcceleration T G.time_nonneg G.A G.A₁ t) q n)
        2 (liftMeasure P)).toReal ≤
          G.accelerationAmplitude*G.accelerationRadius^n*(n.factorial : ℝ)^2 :=
  Euler.SmoothCylinderFlow.materialAccelerationJet_memLp_and_bound P T G.time_nonneg G.A G.A₁
    G.periodic G.periodic_time G.divergence G.B G.R G.C G.S G.C₁ G.S₁
    G.B_nonneg G.R_pos G.C_nonneg G.S_nonneg G.C₁_nonneg G.S₁_nonneg
    G.small G.sup_bound G.integrable G.lp_bound G.integrable_time G.lp_bound_time n t

/-- The physical displacement field of the graph flow at time `t`. -/
@[expose] def displacementField (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) :
    SmoothL2Field (ℝ^3) :=
  physicalField P (displacement T G.time_nonneg G.A t)
    (by exact Euler.SmoothCylinderFlow.coverDisplacement_deck P T G.time_nonneg G.A G.periodic t)
    (displacement_contDiff T G.time_nonneg G.A t) k m (T*G.C) G.velocityRadius
    (fun n ↦ by exact (G.displacement_cylinder_bound t n).1)
        (fun n ↦ by exact (G.displacement_cylinder_bound t n).2)
    ell hell (fst ℝ (ℝ^3) ℝ)

/-- The physical velocity field of the graph flow at time `t`. -/
@[expose] def velocityField (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) :
    SmoothL2Field (ℝ^3) :=
  physicalField P (materialVelocity T G.time_nonneg G.A t) (G.velocity_periodic t)
    (G.velocity_smooth t)
    k m G.C G.velocityRadius
    (fun n ↦ by exact (G.velocity_cylinder_bound t n).1)
    (fun n ↦ by exact (G.velocity_cylinder_bound t n).2)
    ell hell (fst ℝ (ℝ^3) ℝ)

/-- The physical acceleration field of the graph flow at time `t`. -/
@[expose] def accelerationFieldL2 (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) :
    SmoothL2Field (ℝ^3) :=
  physicalField P (materialAcceleration T G.time_nonneg G.A G.A₁ t)
    (G.acceleration_periodic t)
        (G.acceleration_smooth t) k m G.accelerationAmplitude G.accelerationRadius
    (fun n ↦ by exact (G.acceleration_cylinder_bound t n).1)
        (fun n ↦ by exact (G.acceleration_cylinder_bound t n).2)
    ell hell (fst ℝ (ℝ^3) ℝ)

/-- For `ℓ ≤ 1`, the physical displacement has jet bound with amplitude
`√(2/P + 2P)·T C·(1 + velocityRadius)` and radius `ℓ⁻¹·4·velocityRadius·(1 + |k|‖m‖)`. -/
theorem displacementField_bound (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    (G.displacementField k m ell hell t).HasJetBound
      (Real.sqrt (2/P+2*P)*(T*G.C)*(1+G.velocityRadius))
      (ell⁻¹*(4*G.velocityRadius*graphFactor k m)) :=
  physicalField_bound P _ _ _ k m (T*G.C) G.velocityRadius _ _ ell hell hell1
    (fst ℝ (ℝ^3) ℝ) (norm_fst_le ..)

/-- For `ℓ ≤ 1`, the physical velocity has jet bound with amplitude
`√(2/P + 2P)·C·(1 + velocityRadius)` and radius `ℓ⁻¹·4·velocityRadius·(1 + |k|‖m‖)`. -/
theorem velocityField_bound (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    (G.velocityField k m ell hell t).HasJetBound
      (Real.sqrt (2/P+2*P)*G.C*(1+G.velocityRadius)) (ell⁻¹*(4*G.velocityRadius*graphFactor k m)) :=
  physicalField_bound P _ _ _ k m G.C G.velocityRadius _ _ ell hell hell1 (fst ℝ (ℝ^3) ℝ)
    (norm_fst_le ..)

/-- For `ℓ ≤ 1`, the physical acceleration has jet bound with amplitude
`√(2/P + 2P)·accelerationAmplitude·(1 + accelerationRadius)` and radius
`ℓ⁻¹·4·accelerationRadius·(1 + |k|‖m‖)`. -/
theorem accelerationField_bound (k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    (G.accelerationFieldL2 k m ell hell t).HasJetBound
      (Real.sqrt (2/P+2*P)*G.accelerationAmplitude*(1+G.accelerationRadius))
      (ell⁻¹*(4*G.accelerationRadius*graphFactor k m)) :=
  physicalField_bound P _ _ _ k m G.accelerationAmplitude G.accelerationRadius _ _ ell hell hell1
    (fst ℝ (ℝ^3) ℝ) (norm_fst_le ..)

variable (k : ℝ) (m : ℝ^3)
  (hgraph : ∀ t z, graphConstraint k m (G.A.field t z) = 0)

include hgraph in
/-- Under the graph constraint, the physical displacement is the displacement of the flow of the
physical coefficient. -/
theorem displacementField_eq (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G.displacementField k m ell hell t).field x =
      displacement T G.time_nonneg (physicalCoefficient k m T G.A ell) t x :=
  (physical_displacement_eq k m T G.time_nonneg G.A hgraph ell hell.ne' t x).symm

include hgraph in
/-- Under the graph constraint, the physical velocity is the material velocity of the flow of the
physical coefficient. -/
theorem velocityField_eq (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (G.velocityField k m ell hell t).field x =
      materialVelocity T G.time_nonneg (physicalCoefficient k m T G.A ell) t x :=
  (physical_materialVelocity_eq k m T G.time_nonneg G.A hgraph ell t x).symm

end Data
end Euler.PhysicalGraphFlowBounds
