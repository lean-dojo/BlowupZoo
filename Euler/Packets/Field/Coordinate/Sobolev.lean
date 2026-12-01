/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Residual.Coordinate
public import Euler.Packets.Correction.SourceData
public import Euler.Correction.Equation.ResidualCancellation

/-!
# The coordinate residual identity in every Sobolev space

In the coordinates `z = k F⁻¹ W`, the packet residual equation becomes an identity between
Sobolev realizations of order `q ≥ 6`: the residual is the time derivative of the coordinates
plus the transport nonlinearity with the source coefficients. This identity discharges the
approximation equation of the all-order correction data built from the coordinates.

## Main definitions

* `normalizedResidual`: the pointwise residual in the normalized coordinates.
* `coordinateData`: the all-order correction data of the coordinate field and its residual.

## Main results

* `sobolev_residual_identity`: the residual identity between order `q` realizations.
* `approximation_hasDerivWithinAt`, `approximation_hasDerivAt`: the approximation equation of
  `coordinateData`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCoordinates

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.PacketPointJets
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.PacketCorrectionCoefficients
  Euler.TransversePacketProvider Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.CylinderSmoothOrbit Euler.SobolevCoefficientPressure
  Euler.SobolevTransport Euler.CorrectionOperators Euler.CorrectionResidualCancellation
  Euler.VolterraConvolution Euler.MetricTransport Euler.LiftedWeakDerivative
  Euler.LpCylinderTranslation
open scoped ContDiff

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

variable {P : ℝ} [Fact (0 < P)]

/-- Multiplication by a coefficient commutes with evaluation, almost everywhere. -/
private theorem coefficient_value_ae {T : ℝ} {a : Domain → ℝ^3 →L[ℝ] ℝ^3}
    (A : Coefficient T a) (q : ℕ) (t : Icc (0 : ℝ) T)
    (u : SobolevSpace P q) (f : LiftDomain P → ℝ^3)
    (hu : (value P u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f) :
    (value P (coefficientSobolevOperator P ((A.toCoefficientTower P).jet q t) u) :
      LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fun x ↦ A.path t x.1 (f x) := by
  rw [Coefficient.toCoefficientTower_sobolev_value P A q t u]
  filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure P) (fieldLift P (A.path t))
    (value P u), hu] with x hA hf
  exact hA.trans (congrArg (A.path t x.1) hf)

/-- The transport bilinear form evaluates to the pointwise transport term, almost everywhere. -/
private theorem transport_value_ae {T : ℝ} {z : VectorField}
    (Z : Field P T z) (κ : ℝ) (m : ℝ^3) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    (value P (transportBilinear P hq (velocityComponents κ m)
      (velocityComponents_norm κ m hκ hm)
      (Z.toFieldTower.realization (q+1) t) (Z.toFieldTower.realization (q+1) t)) :
        LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fun x ↦
      fieldFDeriv P (pointField P Z.path Z.orbit t) x
        (transportDirection κ m (pointField P Z.path Z.orbit t x)) := by
  have h := transportBilinear_ae P hq (velocityComponents κ m)
    (velocityComponents_norm κ m hκ hm) _ _ _ _
    (Z.toFieldTower_value_ae (q+1) t) (Z.toFieldTower_value_ae (q+1) t)
    (pointField_smooth P Z.path Z.orbit t)
  filter_upwards [h] with x hx
  rw [hx, ← velocityComponents_direction κ m]
  change (∑ i : Fin 4, velocityComponents κ m i (pointField P Z.path Z.orbit t x) •
      fieldFDeriv P (pointField P Z.path Z.orbit t) x (standardDirection i)) = _
  rw [map_sum]
  simp only [map_smul]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

/-- The pointwise residual in the normalized coordinates. -/
@[expose] def normalizedResidual (k : ℝ) (W : VectorField) (p : ScalarField) (z : Domain) : ℝ^3 :=
  k • rawInverse D z (slicedMomentumResidual (Icc (0 : ℝ) D.T) k⁻¹
    (rawInverse D z) (D.strain z) (D.normalField z) W p z)

/-- The nonlinearity of the correction data evaluates to the pointwise nonlinearity, almost
everywhere. -/
private theorem nonlinearity_value_ae (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (R : Field P D.T r)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) D.T) :
    (value P (nonlinearity P ((correctionDataOfFields D P κ hκ Z R).atOrder P q) hq t
      (Z.toFieldTower.realization (q+1) t)) : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fun x ↦ (linearCoefficient D).path t x.1 (pointField P Z.path Z.orbit t x) +
        fieldFDeriv P (pointField P Z.path Z.orbit t) x
          (transportDirection κ D.m₀ (pointField P Z.path Z.orbit t x)) +
        ∑ i : Fin 3, (pointField P Z.path Z.orbit t x) i •
          (quadraticCoefficient D κ i).path t x.1 (pointField P Z.path Z.orbit t x) := by
  let u := Z.toFieldTower.realization (q+1) t
  let a := coefficientSobolevOperator P ((linearTower D P).jet q t) (truncateOperator P q u)
  let b := transportBilinear P hq (velocityComponents κ D.m₀)
    (velocityComponents_norm κ D.m₀ hκ D.m₀_unit.le) u u
  let c := algebraicBilinear P hq
    (fun i ↦ coefficientSobolevOperator P ((quadraticTower D P κ i).jet q t)) u u
  have ha := coefficient_value_ae (linearCoefficient D) q t (truncateOperator P q u)
    (pointField P Z.path Z.orbit t) (by
      simpa only [value_truncateOperator] using Z.toFieldTower_value_ae (q+1) t)
  have hb := transport_value_ae Z κ D.m₀ hκ D.m₀_unit.le q hq t
  have hc := algebraicBilinear_ae P hq (fun i ↦ (quadraticTower D P κ i).coefficient t)
    (fun i ↦ (quadraticTower D P κ i).jet q t) u u _ _
    (Z.toFieldTower_value_ae (q+1) t) (Z.toFieldTower_value_ae (q+1) t)
  change ((valueOperator P q) (a+(b+c)) : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] _
  rw [map_add, map_add]
  filter_upwards [Lp.coeFn_add (value P a) (value P b+value P c),
    Lp.coeFn_add (value P b) (value P c), ha, hb, hc] with x hx hy ha hb hc
  change (value P a + (value P b + value P c)) x = _
  simp only [Pi.add_apply] at hx hy
  change (value P a) x = _ at ha
  change (value P b) x = _ at hb
  change (value P c) x = _ at hc
  rw [hx, hy, ha, hb, hc]
  simp only [add_assoc, quadraticTower, Coefficient.toCoefficientTower_coefficient]

section Equation

variable (k : ℝ) (hκ : |k⁻¹| ≤ 1)
  {W Wt : VectorField} (G : Field P D.T W) (Gt : Field P D.T Wt)
  (hW : TimeDerivative D.T_pos.le G Gt) (p : ScalarField)
  (R : Field P D.T (normalizedResidual D k W p))
  (Pa : Field P D.T (coordinatePressure D k p))

/-- The all-order correction data with approximation `coordinateField D G k`, residual `R` and
the deformation coefficients of `D` at `κ = k⁻¹`. -/
@[expose] def coordinateData : Euler.AllOrderCorrectionData.Data P D.T :=
  correctionDataOfFields D P k⁻¹ hκ (coordinateField D G k) R

include hW in
/-- The residual identity between order `q` Sobolev realizations. -/
private theorem sobolev_residual_identity (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) D.T) :
    R.toFieldTower.realization q t =
      (coordinateTimeField D G Gt k).toFieldTower.realization q t +
        nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq t
          ((coordinateField D G k).toFieldTower.realization (q+1) t) +
        coefficientSobolevOperator P ((metricTower D P).jet q t)
          (Pa.toFieldTower.realization q t) := by
  let Z := coordinateField D G k
  let Zt := coordinateTimeField D G Gt k
  let A := coordinateData D k hκ G p R
  let N := nonlinearity P (A.atOrder P q) hq t (Z.toFieldTower.realization (q+1) t)
  let Q := coefficientSobolevOperator P ((metricTower D P).jet q t)
    (Pa.toFieldTower.realization q t)
  have hn := nonlinearity_value_ae D k⁻¹ hκ Z R q hq t
  have hp := coefficient_value_ae (metricCoefficient D) q t
    (Pa.toFieldTower.realization q t) (pointField P Pa.path Pa.orbit t)
    (Pa.toFieldTower_value_ae q t)
  apply value_injective P
  change value P (R.toFieldTower.realization q t) =
    (valueOperator P q) (Zt.toFieldTower.realization q t+N+Q)
  rw [map_add, map_add]
  apply Lp.ext
  filter_upwards [R.toFieldTower_value_ae q t, Zt.toFieldTower_value_ae q t, hn, hp,
    Lp.coeFn_add (value P (Zt.toFieldTower.realization q t)) (value P N),
    Lp.coeFn_add (value P (Zt.toFieldTower.realization q t)+value P N) (value P Q)]
    with x hr ht hn hp hs hs'
  change (value P (R.toFieldTower.realization q t)) x =
    (value P (Zt.toFieldTower.realization q t)+value P N+value P Q) x
  simp only [Pi.add_apply] at hs hs'
  change (value P N) x = _ at hn
  change (value P Q) x = _ at hp
  rw [hr, hs', hs, ht, hn, hp]
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have he := normalized_residual D G Gt k hW p t x.1 θ
  change normalizedResidual D k W p (t, (x.1, θ)) = _ at he
  rw [R.raw_eq t x.1 θ, Zt.raw_eq t x.1 θ] at he
  simp only [transport, algebraic] at he
  rw [Z.raw_fderiv t x.1 θ, (linearCoefficient D).raw_eq t x.1 θ,
    (metricCoefficient D).raw_eq t x.1 θ, Pa.raw_eq t x.1 θ] at he
  simp only [Z.raw_eq t x.1 θ] at he
  have hquad (i : Fin 3) : rawQuadratic D k⁻¹ i (t, (x.1, θ)) =
      (quadraticCoefficient D k⁻¹ i).path t x.1 :=
    (quadraticCoefficient D k⁻¹ i).raw_eq t x.1 θ
  simp only [hquad, hθ] at he
  simpa only [transportDirection, add_assoc] using he

include hW in
/-- At every order `q ≥ 6`, the time derivative of the approximation is its residual minus the
nonlinearity and the pressure term. -/
private theorem approximation_hasDerivWithinAt (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt
      (extendPath D.T D.T_pos.le ((coordinateData D k hκ G p R).approximation.realization q))
      ((coordinateData D k hκ G p R).residual.realization q t -
        nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq t
          ((coordinateData D k hκ G p R).approximation.realization (q+1) t) -
        coefficientSobolevOperator P ((coordinateData D k hκ G p R).metric.jet q t)
          (Pa.toFieldTower.realization q t)) (Icc (0 : ℝ) D.T) t := by
  have hd := (coordinateField D G k).toFieldTower_hasDerivWithinAt
    (coordinateTimeField D G Gt k) D.T_pos.le (coordinateField_time D G Gt k hW) q t
  apply hd.congr_deriv
  change (coordinateTimeField D G Gt k).toFieldTower.realization q t =
    R.toFieldTower.realization q t -
      nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq t
        ((coordinateField D G k).toFieldTower.realization (q+1) t) -
      coefficientSobolevOperator P ((metricTower D P).jet q t) (Pa.toFieldTower.realization q t)
  rw [sobolev_residual_identity D k hκ G Gt hW p R Pa q hq t]
  abel

include hW in
/-- Two-sided time derivative of the approximation on the open time interval. -/
theorem approximation_hasDerivAt (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt
      (extendPath D.T D.T_pos.le ((coordinateData D k hκ G p R).approximation.realization q))
      ((coordinateData D k hκ G p R).residual.realization q ⟨t, ht.1.le, ht.2.le⟩ -
        nonlinearity P ((coordinateData D k hκ G p R).atOrder P q) hq ⟨t, ht.1.le, ht.2.le⟩
          ((coordinateData D k hκ G p R).approximation.realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
        coefficientSobolevOperator P
            ((coordinateData D k hκ G p R).metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          (Pa.toFieldTower.realization q ⟨t, ht.1.le, ht.2.le⟩)) t :=
  (approximation_hasDerivWithinAt D k hκ G Gt hW p R Pa q hq
    ⟨t, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Equation

end Euler.PacketCoordinates
