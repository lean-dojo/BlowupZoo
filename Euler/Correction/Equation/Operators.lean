/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Transport.Bilinear
public import Euler.Analysis.Sobolev.Pressure.Coefficient
public import Euler.Analysis.Cylinder.Algebra.Vector

/-!
# Operators of the correction equation

The quadratic part of the correction equation is the transport term plus the order-zero terms
`Σᵢ Cᵢ(uᵢ v)`, each given by coefficient multiplication after a derivative-free coordinate product.
Postcomposition by a bounded operator and linearization about the approximate solution preserve
continuity in time, and coefficient multiplication gives the classical order-zero quadratic field
almost everywhere.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionOperators

open MeasureTheory Euler.LiftedGradientSpace Euler.SpatialSobolevInverse Euler.CylinderSobolev
  Euler.CylinderSobolevSpace Euler.SobolevL2Product Euler.SobolevTransport
  Euler.SobolevCoefficientPressure Euler.VectorCylinder
open scoped Topology ContDiff ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Postcompose a continuous bilinear map by a bounded operator. -/
@[expose] def postcompose (A : Y →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) : X →L[ℝ] X →L[ℝ] Y :=
  (ContinuousLinearMap.compL ℝ X Y Y A).comp B

/-- Pointwise formula for the postcomposed bilinear map. -/
@[simp] theorem postcompose_apply (A : Y →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (u v : X) :
    postcompose A B u v = A (B u v) := by rfl

/-- Linearization of a quadratic term `B` with linear part `C` about the approximate solution `z`.
-/
@[expose] def linearize (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z : X) : X →L[ℝ] Y :=
  B z + B.flip z + C

/-- Pointwise formula for the linearization: `B(z, e) + B(e, z) + C e`. -/
@[simp] theorem linearize_apply (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z e : X) :
    linearize B C z e = B z e + B e z + C e := by rfl

/-- Continuous data give continuous linearized operators. -/
theorem linearize_continuous {T : Type*} [TopologicalSpace T]
    (B : T → X →L[ℝ] X →L[ℝ] Y) (C : T → X →L[ℝ] Y) (z : T → X)
    (hB : Continuous B) (hC : Continuous C) (hz : Continuous z) :
    Continuous (fun t ↦ linearize (B t) (C t) (z t)) := by
  have hflip : Continuous (fun t ↦ (B t).flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ X X Y).continuous.comp hB
  exact ((hB.clm_apply hz).add (hflip.clm_apply hz)).add hC

variable (period : ℝ) [Fact (0 < period)]

/-- Local shortcut for the `SeminormedAddCommGroup` instance on the bilinear Sobolev maps. -/
local instance sobolevBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period q) :=
        inferInstance

/-- The derivative-free coordinate product on the input Sobolev level. -/
@[expose] def coordinateProduct {q : ℕ} (hq : 6 ≤ q) (i : Fin 3) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  (productHqBilinear period hq (coordinate 3 i) (coordinate_norm_le 3 i)).bilinearComp
    (truncateOperator period q) (truncateOperator period q)

/-- Pointwise formula for the coordinate product. -/
@[simp] theorem coordinateProduct_apply {q : ℕ} (hq : 6 ≤ q) (i : Fin 3)
    (u v : SobolevSpace period (q + 1)) :
    coordinateProduct period hq i u v = productHq period hq (coordinate 3 i)
      (coordinate_norm_le 3 i)
      (truncateOperator period q u) (truncateOperator period q v) := by rfl

/-- The order-zero quadratic coefficient terms, Σ Cᵢ(uᵢ v). -/
@[expose] def algebraicBilinear {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  ∑ i : Fin 3, postcompose (C i) (coordinateProduct period hq i)

/-- Pointwise formula for the order-zero quadratic terms. -/
theorem algebraicBilinear_apply {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (u v : SobolevSpace period (q + 1)) :
    algebraicBilinear period hq C u v = ∑ i : Fin 3, C i (coordinateProduct period hq i u v) := by
  rfl

/-- The full bilinear nonlinearity of the transformed Euler equation. -/
@[expose] def eulerBilinear {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  transportBilinear period hq L hL + algebraicBilinear period hq C

/-- The order-zero quadratic terms are bounded by the `H^q` norms of both factors, hence by
`(Σᵢ ‖Cᵢ‖) C_q ‖u‖_{H^q} ‖v‖_{H^{q+1}}`. -/
theorem algebraicBilinear_norm_le {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (u v : SobolevSpace period (q + 1)) :
    ‖algebraicBilinear period hq C u v‖ ≤
      (∑ i, ‖C i‖) * sobolevProductConstant period q * ‖truncateOperator period q u‖ * ‖v‖ := by
  rw [algebraicBilinear_apply]
  calc ‖∑ i : Fin 3, C i (coordinateProduct period hq i u v)‖
      ≤ ∑ i : Fin 3, ‖C i (coordinateProduct period hq i u v)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3,
          ‖C i‖ * (sobolevProductConstant period q * ‖truncateOperator period q u‖ * ‖v‖) :=
        Finset.sum_le_sum fun i _ ↦ ((C i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left
            ((productHq_norm period hq (coordinate 3 i) (coordinate_norm_le 3 i)
              (truncateOperator period q u) (truncateOperator period q v)).trans
              (mul_le_mul_of_nonneg_left (truncateOperator_bound period v)
                (mul_nonneg (sobolevProductConstant_nonneg period q) (norm_nonneg _))))
            (norm_nonneg _))
    _ = (∑ i, ‖C i‖) * sobolevProductConstant period q * ‖truncateOperator period q u‖ * ‖v‖ := by
        rw [← Finset.sum_mul]
        ring

/-- The bilinear nonlinearity is tame: it is bounded by the `H^q` norm of its first argument and the
`H^{q+1}` norm of its second, `‖B(u, v)‖_{H^q} ≤ (4 + Σᵢ ‖Cᵢ‖) C_q ‖u‖_{H^q} ‖v‖_{H^{q+1}}`. -/
theorem eulerBilinear_norm_le {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (u v : SobolevSpace period (q + 1)) :
    ‖eulerBilinear period hq L hL C u v‖ ≤
      (4 + ∑ i, ‖C i‖) * sobolevProductConstant period q * ‖truncateOperator period q u‖ * ‖v‖ := by
  change ‖transportBilinear period hq L hL u v + algebraicBilinear period hq C u v‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add (transportBilinear_norm_le period hq L hL u v)
    (algebraicBilinear_norm_le period hq C u v)).trans_eq (by ring))

/-- Coefficient multiplication gives the classical order-zero quadratic field. -/
theorem algebraicBilinear_ae {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, CoefficientJet period standardDirection q (C i))
    (u v : SobolevSpace period (q + 1)) (f g : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g) :
    (value period
        (algebraicBilinear period hq (fun i ↦ coefficientSobolevOperator period (K i)) u v) :
      LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
        (fun x ↦ ∑ i : Fin 3, f x i • (C i).coefficient x (g x)) := by
  rw [algebraicBilinear_apply]
  change ((valueOperator period q) (∑ i : Fin 3, _) : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period] _
  rw [map_sum]
  have hi (i : Fin 3) :
      (value period (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v)) :
        LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
          (fun x ↦ f x i • (C i).coefficient x (g x)) := by
    rw [coefficientSobolevOperator_value]
    have hpr := productHq_ae period hq (coordinate 3 i) (coordinate_norm_le 3 i)
      (truncateOperator period q u) (truncateOperator period q v)
    filter_upwards [(C i).operator_ae (value period (coordinateProduct period hq i u v)), hpr, hu,
          hv]
      with x h1 h2 h3 h4
    rw [h1]
    change (C i).coefficient x
        (value period (productHq period hq (coordinate 3 i) (coordinate_norm_le 3 i)
      (truncateOperator period q u) (truncateOperator period q v)) x) = _
    rw [h2, value_truncateOperator, value_truncateOperator, h3, h4, map_smul]
    rfl
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 ↦ value period
    (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v))),
          ae_all_iff.mpr hi] with x hx hall
  simp only [Finset.sum_apply] at hx
  exact hx.trans (Finset.sum_congr rfl (fun i _ ↦ hall i))

end Euler.CorrectionOperators
