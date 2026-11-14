/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.Metric.Basic
public import Euler.Packets.Field.Tower

/-!
# Correction data from the source deformation

The correction problem of §3.6 is posed on `ℝ³_y × T_θ` with the derivatives
`Dᵢ = κ∂_{yᵢ} + (m₀)ᵢ∂_θ` of (3.46) and the metrics `G = F⁻¹F^{-T}`, `K = FᵀF`. Its data are
built here from the source deformation, the lifted approximation `z` and the normalized residual
`r`. The metric, linear and quadratic coefficients are given by explicit formulas. No correction
solution and no energy budget is assumed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Euler.PacketProfileRecursion

/-- Two packet fields with the same time path give the same field tower. -/
theorem toFieldTower_eq_of_path_eq {P T : ℝ} [Fact (0 < P)]
    {raw raw' : VectorField} (G : Field P T raw) (H : Field P T raw')
    (h : G.path = H.path) : G.toFieldTower = H.toFieldTower := by
  cases G
  cases H
  dsimp only at h
  cases h
  rfl

end Euler.PacketCylinderField.Field

namespace Euler.PacketCorrectionCoefficients

open Set Euler.PacketCylinderField Euler.AllOrderCorrectionData Euler.LiftedGradientSpace
  Euler.PacketProfileRecursion

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]

/-- The correction data with frequency `κ`, approximation and residual. -/
@[expose] def correctionData (κ : ℝ) (hκ : |κ| ≤ 1)
    (approximation residual : FieldTower P D.T) : Data P D.T where
  κ := κ
  direction := D.m₀
  scale_bound := hκ
  direction_bound := D.m₀_unit.le
  metric := metricTower D P
  metric_continuous := Coefficient.toCoefficientTower_operator_continuous P (metricCoefficient D)
  coercivity := D.normalLower
  coercivity_pos := D.normalLower_pos
  metric_pos := metricTower_coercive D P
  linear := linearTower D P
  quadratic := quadraticTower D P κ
  approximation := approximation
  residual := residual

/-- The correction data from two packet fields. -/
@[expose] def correctionDataOfFields (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) : Data P D.T :=
  correctionData D P κ hκ Z.toFieldTower G.toFieldTower

/-- The approximation of the field correction data. -/
@[simp] theorem correctionDataOfFields_approximation (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) :
    (correctionDataOfFields D P κ hκ Z G).approximation.field = Z.path := by rfl

/-- The residual of the field correction data. -/
@[simp] theorem correctionDataOfFields_residual (κ : ℝ) (hκ : |κ| ≤ 1)
    {z r : VectorField} (Z : Field P D.T z) (G : Field P D.T r) :
    (correctionDataOfFields D P κ hκ Z G).residual.field = G.path := by rfl

/-- The metric coefficient of the correction data. -/
@[simp] theorem correctionData_metric (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    (((correctionData D P κ hκ Z G).metric).coefficient t).coefficient x =
      (D.FInv.field t x.1).comp (D.FInv.field t x.1).adjoint := by rfl

/-- The linear coefficient of the correction data. -/
@[simp] theorem correctionData_linear (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    (((correctionData D P κ hκ Z G).linear).coefficient t).coefficient x =
      (2 : ℝ) • (D.FInv.field t x.1).comp (D.F₁.field t x.1) := by rfl

/-- The quadratic coefficient of the correction data. -/
theorem correctionData_quadratic (κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (i : Fin 3) (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    (((correctionData D P κ hκ Z G).quadratic i).coefficient t).coefficient x =
      κ • (D.FInv.field t x.1).comp
        (fderiv ℝ (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x.1
          (EuclideanSpace.single i 1)) :=
  quadraticTower_apply D P κ i t x

end Euler.PacketCorrectionCoefficients
