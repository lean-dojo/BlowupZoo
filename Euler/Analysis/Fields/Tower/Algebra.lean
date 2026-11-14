/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Fields.Tower.Representative

/-!
# Linear operations on field towers

Sums, scalar multiples, and products with a smooth coefficient tower of field towers are again field
towers, with the obvious realizations at every Sobolev order. The pointwise representatives behave
as expected: `(A + B).pointField = A.pointField + B.pointField`, and multiplication by a coefficient
tower `C` acts pointwise by the matrix field `C(t, x)`. These are the operations used to assemble
the corrector from the coefficient towers of the source deformation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Euler.CylinderSobolevSpace Euler.SobolevCoefficientPressure
  Euler.MetricTransport

variable {P T : ℝ} [Fact (0 < P)] (A B : Euler.AllOrderCorrectionData.FieldTower P T)

/-- The sum of two field towers. -/
@[expose] def add : Euler.AllOrderCorrectionData.FieldTower P T where
  field := A.field+B.field
  realization q := A.realization q+B.realization q
  value_eq q t := by
    change value P (A.realization q t)+value P (B.realization q t)=_
    rw [A.value_eq,B.value_eq]
    rfl

/-- A constant multiple of a field tower. -/
def smul (c : ℝ) : Euler.AllOrderCorrectionData.FieldTower P T where
  field := c • A.field
  realization q := c • A.realization q
  value_eq q t := by
    change c • value P (A.realization q t)=_
    rw [A.value_eq]
    rfl

/-- The pointwise representative of a sum is the sum of the representatives. -/
theorem add_pointField (t : Icc (0 : ℝ) T) :
    (A.add B).pointField t = fun x ↦ A.pointField t x+B.pointField t x := by
  apply (A.add B).pointField_unique t _
    ((Continuous.uncurry_left t A.pointField_joint_continuous).add
      (Continuous.uncurry_left t B.pointField_joint_continuous))
  filter_upwards [Lp.coeFn_add (A.field t) (B.field t),A.pointField_ae t,B.pointField_ae t]
    with x hs ha hb
  exact hs.trans (congrArg₂ (·+·) ha hb)

/-- The pointwise representative of `c • A` is `c` times that of `A`. -/
theorem smul_pointField (c : ℝ) (t : Icc (0 : ℝ) T) :
    (A.smul c).pointField t = fun x ↦ c • A.pointField t x := by
  apply (A.smul c).pointField_unique t _
    ((Continuous.uncurry_left t A.pointField_joint_continuous).const_smul c)
  filter_upwards [Lp.coeFn_smul c (A.field t),A.pointField_ae t] with x hs ha
  exact hs.trans (congrArg (c • ·) ha)

/-- The product of a field tower with a smooth coefficient tower `C`: at order `q` it applies the
multiplier `C.jet q t` to the `Hᵠ` realization. -/
def multiply (C : CoefficientTower P T) : Euler.AllOrderCorrectionData.FieldTower P T where
  field := (valueOperator P 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    ⟨fun t ↦ coefficientSobolevOperator P (C.jet 0 t) (A.realization 0 t),
      (C.continuous 0).clm_apply (A.realization 0).continuous⟩
  realization q := ⟨fun t ↦ coefficientSobolevOperator P (C.jet q t) (A.realization q t),
    (C.continuous q).clm_apply (A.realization q).continuous⟩
  value_eq q t := by
    change value P (coefficientSobolevOperator P (C.jet q t) (A.realization q t))=
      value P (coefficientSobolevOperator P (C.jet 0 t) (A.realization 0 t))
    rw [coefficientSobolevOperator_value,coefficientSobolevOperator_value,A.value_eq,A.value_eq]

/-- The `L²` field of `A.multiply C` is `C(t)` applied as a multiplication operator to `A(t)`. -/
private theorem multiply_field (C : CoefficientTower P T) (t : Icc (0 : ℝ) T) :
    (A.multiply C).field t = (C.coefficient t).operator (A.field t) := by
  change value P (coefficientSobolevOperator P (C.jet 0 t) (A.realization 0 t))=_
  rw [coefficientSobolevOperator_value,A.value_eq]

/-- Pointwise, `(A.multiply C).pointField t x = C(t, x) (A.pointField t x)`. -/
theorem multiply_pointField (C : CoefficientTower P T) (t : Icc (0 : ℝ) T) :
    (A.multiply C).pointField t =
      fun x ↦ (C.coefficient t).coefficient x (A.pointField t x) := by
  apply (A.multiply C).pointField_unique t _
    ((smoothField_continuous P _ (C.coefficient t).smooth).clm_apply
      (Continuous.uncurry_left t A.pointField_joint_continuous))
  rw [A.multiply_field C t]
  filter_upwards [(C.coefficient t).operator_ae (A.field t),A.pointField_ae t] with x hc ha
  exact hc.trans (congrArg ((C.coefficient t).coefficient x) ha)

end Euler.AllOrderCorrectionData.FieldTower
