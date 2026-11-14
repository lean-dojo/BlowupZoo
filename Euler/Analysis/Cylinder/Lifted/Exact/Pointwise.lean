/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Products.PointMultiplication

public import Euler.Packets.Initialized.ExactLifted
public import Euler.Analysis.Fields.Tower.Representative

/-!
# The exact Sobolev equation holds pointwise

For an exact lifted packet the Sobolev-valued equation, evaluated at points through the canonical
smooth representatives, becomes the normalized pointwise equation
`∂_t u + L u + (V u · ∇) u + ∑_i u_i Q_i u + M π = 0` (`pointwise_equation`). Nothing pointwise is
assumed: the time derivative comes from bounded Sobolev point evaluation of the solved path, and the
nonlinearity is identified almost everywhere with its pointwise formula.

## Main definitions

* `pointNonlinearity`: the pointwise nonlinearity: linear coefficient, transport derivative along
  the lifted velocity, and quadratic coefficients
* `ExactLiftedPacket.pointTimeDerivative`: the pointwise time derivative prescribed by the equation

## Main results

* `pointNonlinearity_continuous`: the pointwise nonlinearity is continuous in space
* `nonlinearity_value_ae`: the Sobolev nonlinearity agrees almost everywhere with the pointwise
  nonlinearity
* `pointEvaluation_nonlinearity`: point evaluation of the Sobolev nonlinearity is the pointwise
  nonlinearity
* `ExactLiftedPacket.pointField_hasDerivAt`: bounded Sobolev evaluation differentiates the solved
  path pointwise in time
* `ExactLiftedPacket.pointwise_equation`: the canonical fields satisfy the normalized pointwise
  equation

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.AllOrderCorrectionData Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SobolevPointEvaluation Euler.SobolevPointMultiplication Euler.SobolevCoefficientPressure
  Euler.CorrectionOperators Euler.CorrectionResidualCancellation Euler.SobolevTransport
  Euler.MetricTransport Euler.TransportDerivatives Euler.LiftedWeakDerivative
  Euler.SpatialSobolevInverse Euler.VectorCylinder Euler.VolterraConvolution
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ}

/-- The L² action of a smooth coefficient agrees almost everywhere with its pointwise action. -/
private theorem coefficient_value_ae (C : SmoothCoefficient P)
    {q : ℕ} (K : CoefficientJet P standardDirection q C)
    (u : SobolevSpace P q) (f : LiftDomain P → ℝ^3)
    (hu : (value P u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f) :
    (value P (coefficientSobolevOperator P K u) : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fun x ↦ C.coefficient x (f x) := by
  rw [coefficientSobolevOperator_value]
  filter_upwards [C.operator_ae (value P u),hu] with x hc hf
  exact hc.trans (congrArg (C.coefficient x) hf)

/-- The pointwise nonlinearity: linear coefficient, transport derivative along the lifted velocity,
and quadratic coefficients. -/
@[expose] def pointNonlinearity (A : Data P T) (Z : FieldTower P T)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) : ℝ^3 :=
  (A.linear.coefficient t).coefficient x (Z.pointField t x) +
    fieldFDeriv P (Z.pointField t) x (transportDirection A.κ A.direction (Z.pointField t x)) +
    ∑ i : Fin 3, (Z.pointField t x) i •
      ((A.quadratic i).coefficient t).coefficient x (Z.pointField t x)

/-- The pointwise nonlinearity is continuous in space. -/
private theorem pointNonlinearity_continuous (A : Data P T) (Z : FieldTower P T)
    (t : Icc (0 : ℝ) T) : Continuous (pointNonlinearity P A Z t) := by
  have hZ := smoothField_continuous P _ (Z.pointField_smooth t)
  have hDZ := smoothField_continuous P _ (fieldFDeriv_smooth P _ (Z.pointField_smooth t))
  have hdir : Continuous (fun x ↦ transportDirection A.κ A.direction (Z.pointField t x)) :=
    (hZ.const_smul A.κ).prodMk (continuous_const.inner hZ)
  have hC := smoothField_continuous P _ (A.linear.coefficient t).smooth
  have hsum : Continuous (fun x ↦ ∑ i : Fin 3, (Z.pointField t x) i •
      ((A.quadratic i).coefficient t).coefficient x (Z.pointField t x)) := by
    apply continuous_finsetSum
    intro i _
    exact ((coordinate 3 i).continuous.comp hZ).smul
      ((smoothField_continuous P _ ((A.quadratic i).coefficient t).smooth).clm_apply hZ)
  exact ((hC.clm_apply hZ).add (hDZ.clm_apply hdir)).add hsum

/-- The Sobolev nonlinearity agrees almost everywhere with the pointwise nonlinearity. -/
theorem nonlinearity_value_ae (A : Data P T) (Z : FieldTower P T)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    (value P (nonlinearity P (A.atOrder P q) hq t (Z.realization (q+1) t)) :
      LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] pointNonlinearity P A Z t := by
  let u := Z.realization (q+1) t
  let a := coefficientSobolevOperator P (A.linear.jet q t) (truncateOperator P q u)
  let b := transportBilinear P hq (velocityComponents A.κ A.direction)
    (velocityComponents_norm A.κ A.direction A.scale_bound A.direction_bound) u u
  let c := algebraicBilinear P hq
    (fun i ↦ coefficientSobolevOperator P ((A.quadratic i).jet q t)) u u
  have hu : (value P u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] Z.pointField t := by
    rw [Z.value_eq]
    exact Z.pointField_ae t
  have ha := coefficient_value_ae P (A.linear.coefficient t) (A.linear.jet q t)
    (truncateOperator P q u) (Z.pointField t) (by simpa only [value_truncateOperator] using hu)
  have hb := transportBilinear_ae P hq (velocityComponents A.κ A.direction)
    (velocityComponents_norm A.κ A.direction A.scale_bound A.direction_bound)
    u u (Z.pointField t) (Z.pointField t) hu hu (Z.pointField_smooth t)
  have hc := algebraicBilinear_ae P hq (fun i ↦ (A.quadratic i).coefficient t)
    (fun i ↦ (A.quadratic i).jet q t) u u (Z.pointField t) (Z.pointField t) hu hu
  change ((valueOperator P q) (a+(b+c)) : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] _
  rw [map_add,map_add]
  filter_upwards [Lp.coeFn_add (value P a) (value P b+value P c),
    Lp.coeFn_add (value P b) (value P c),ha,hb,hc] with x hx hy ha hb hc
  change (value P a+(value P b+value P c)) x = _
  simp only [Pi.add_apply] at hx hy
  change (value P a) x = _ at ha
  change (value P b) x = _ at hb
  change (value P c) x = _ at hc
  rw [hx,hy,ha,hb,hc]
  have hd : (∑ i : Fin 4, velocityComponents A.κ A.direction i (Z.pointField t x) •
      fieldDerivative P (standardDirection i) (Z.pointField t) x) =
      fieldFDeriv P (Z.pointField t) x (transportDirection A.κ A.direction (Z.pointField t x)) := by
    rw [← velocityComponents_direction A.κ A.direction, map_sum]
    simp only [map_smul]
    rfl
  rw [hd]
  exact (add_assoc _ _ _).symm

/-- Point evaluation of the Sobolev nonlinearity is the pointwise nonlinearity. -/
private theorem pointEvaluation_nonlinearity (A : Data P T) (Z : FieldTower P T)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    pointEvaluation P x (restrictOperator P (by omega : 3 ≤ q)
      (nonlinearity P (A.atOrder P q) hq t (Z.realization (q+1) t))) =
      pointNonlinearity P A Z t x := by
  apply pointEvaluation_eq P x _ _ (pointNonlinearity_continuous P A Z t)
  simpa only [value_restrictOperator] using nonlinearity_value_ae P A Z q hq t

namespace ExactLiftedPacket

variable {P} {hT : 0 < T} {A : Data P T} {B : Budget P hT A}
  (S : ExactLiftedPacket P hT A B)

/-- The pointwise time derivative prescribed by the equation. -/
def pointTimeDerivative (t : Icc (0 : ℝ) T) (x : LiftDomain P) : ℝ^3 :=
  -pointNonlinearity P A S.velocity t x -
    (A.metric.coefficient t).coefficient x (S.pressure.pointField t x)

/-- Bounded Sobolev evaluation differentiates the solved path pointwise in time. -/
theorem pointField_hasDerivAt (x : LiftDomain P) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ S.velocity.pointField (projIcc 0 T hT.le r) x)
      (S.pointTimeDerivative ⟨t,ht.1.le,ht.2.le⟩ x) t := by
  have h :=
    ((pointEvaluation P x).comp (restrictOperator P (by omega : 3 ≤ 6))).hasFDerivAt.comp_hasDerivAt
        t
    (S.equation 6 le_rfl t ht)
  have hfun : (fun r ↦ (pointEvaluation P x).comp (restrictOperator P (by omega : 3 ≤ 6))
      (extendPath T hT.le (S.velocity.realization 6) r)) =
      fun r ↦ S.velocity.pointField (projIcc 0 T hT.le r) x := by
    funext r
    exact (S.velocity.pointField_eq_high 6 (by omega) _ x).symm
  change HasDerivAt (fun r ↦ (pointEvaluation P x).comp (restrictOperator P (by omega : 3 ≤ 6))
    (extendPath T hT.le (S.velocity.realization 6) r)) _ t at h
  rw [hfun] at h
  simp only [comp_apply,map_sub,map_neg] at h
  rw [pointEvaluation_nonlinearity P A S.velocity 6 le_rfl,
    pointEvaluation_coefficient P (by omega : 3 ≤ 6),
    ← S.pressure.pointField_eq_high 6 (by omega)] at h
  exact h

/-- The canonical fields satisfy the normalized pointwise equation. -/
theorem pointwise_equation (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    S.pointTimeDerivative t x +
      (A.linear.coefficient t).coefficient x (S.velocity.pointField t x) +
      fieldFDeriv P (S.velocity.pointField t) x
        (transportDirection A.κ A.direction (S.velocity.pointField t x)) +
      (∑ i : Fin 3, (S.velocity.pointField t x) i •
        ((A.quadratic i).coefficient t).coefficient x (S.velocity.pointField t x)) +
      (A.metric.coefficient t).coefficient x (S.pressure.pointField t x) = 0 := by
  unfold pointTimeDerivative pointNonlinearity
  abel

end ExactLiftedPacket
end Euler.AllOrderDriftCorrection
