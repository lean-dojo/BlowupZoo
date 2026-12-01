/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Equation.Operators
import Euler.Analysis.Sobolev.Pressure.Time
public import Euler.Original.Correction.Quadratic.HeatLocal

/-!
# Time-dependent coefficients of the correction equation

Continuous coefficient multipliers act continuously on bilinear products, so the order-zero and
transport nonlinearities are continuous in time. The Sobolev pressure projection is a continuous
coefficient path. Together they give the coefficient data of the correction equation (3.51), whose
source is the pressure projection of the residual plus the nonlinear increment about `z`, and is
divergence free for every input.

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

open MeasureTheory InnerProductSpace Set Euler.LiftedGradientSpace Euler.SpatialSobolevInverse
  Euler.CylinderSobolev Euler.CylinderSobolevSpace Euler.SobolevCoefficientPressure
  Euler.QuadraticSource
open scoped Topology

variable {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace T]

/-- Continuous coefficient multipliers act continuously on any fixed bilinear product. -/
private theorem postcompose_continuous (A : T → Y →L[ℝ] Y) (hA : Continuous A)
    (B : X →L[ℝ] X →L[ℝ] Y) : Continuous (fun t ↦ postcompose (A t) B) :=
  ((ContinuousLinearMap.compL ℝ X Y Y).continuous.comp hA).clm_comp_const B

variable (period : ℝ) [Fact (0 < period)]

/-- Local shortcut for the `SeminormedAddCommGroup` instance on the bilinear Sobolev maps. -/
local instance timeSobolevBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period q) :=
        inferInstance

/-- Time continuity of the order-zero quadratic terms. -/
private theorem algebraicBilinear_continuous {q : ℕ} (hq : 6 ≤ q)
    (C : T → Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (hC : ∀ i, Continuous (fun t ↦ C t i)) : Continuous
    (fun t ↦ algebraicBilinear period hq (C t)) := by
  apply continuous_finsetSum
  intro i _
  exact postcompose_continuous (fun t ↦ C t i) (hC i) (coordinateProduct period hq i)

/-- Time continuity of the transport-plus-algebraic Euler nonlinearity. -/
private theorem eulerBilinear_continuous {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C : T → Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (hC : ∀ i, Continuous (fun t ↦ C t i)) : Continuous
    (fun t ↦ eulerBilinear period hq L hL (C t)) := by
  have ht : Continuous (fun _ : T ↦ Euler.SobolevTransport.transportBilinear period hq L hL) :=
      continuous_const
  exact ht.add (algebraicBilinear_continuous period hq C hC)

/-- The Sobolev pressure projection as a continuous coefficient path. -/
@[expose] def pressureProjectionPath {q : ℕ}
    (G : T → SmoothCoefficient period) (K : ∀ t, CoefficientJet period standardDirection q (G t))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c * ‖v‖ ^ 2 ≤ ⟪(G t).coefficient x v, v⟫_ℝ)
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (K t))) :
    C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q) where
  toFun t := projectedSourceOperator period (K t) κ m c hc (hpos t)
  continuous_toFun := by
    exact continuous_iff_continuousAt.mpr fun t ↦
      projectedSource_continuousAt period G K κ m c hc hpos t hG.continuousAt

variable {q : ℕ} (hq : 6 ≤ q)
  (G : T → SmoothCoefficient period) (K : ∀ t, CoefficientJet period standardDirection q (G t))
  (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
  (hpos : ∀ t x v, c * ‖v‖ ^ 2 ≤ ⟪(G t).coefficient x v, v⟫_ℝ)
  (hG : Continuous (fun t ↦ coefficientSobolevOperator period (K t)))
  (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
  (C₀ : C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
  (C : Fin 3 → C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
  (z : C(T, SobolevSpace period (q + 1))) (r : C(T, SobolevSpace period q))

include hq κ m hc hpos hG hL C₀ z r

/-- Concrete coefficient data for the correction equation (3.51): pressure, transport, and
order-zero coefficient multipliers. -/
@[expose] def correctionCoefficients :
    Coefficients T (SobolevSpace period (q+1)) (SobolevSpace period q) where
  projection := pressureProjectionPath period G K κ m c hc hpos hG
  forcing := r
  linear := ⟨fun t ↦ linearize (eulerBilinear period hq L hL (fun i ↦ C i t))
      ((C₀ t).comp (truncateOperator period q)) (z t),
    by
      exact linearize_continuous _ _ _
        (eulerBilinear_continuous period hq L hL _ (fun i ↦ (C i).continuous))
        (C₀.continuous.clm_comp_const (truncateOperator period q)) z.continuous⟩
  quadratic := ⟨fun t ↦ eulerBilinear period hq L hL (fun i ↦ C i t),
    by exact eulerBilinear_continuous period hq L hL _ (fun i ↦ (C i).continuous)⟩

/-- The correction source is the pressure projection of the residual plus the nonlinear increment
about `z`.
-/
private theorem correction_source_identity
    (t : T) (e : SobolevSpace period (q + 1)) :
    (correctionCoefficients period hq G K κ m c hc hpos hG L hL C₀ C z r).apply t e =
      -(projectedSourceOperator period (K t) κ m c hc (hpos t)
        (r t + C₀ t (truncateOperator period q e) +
          eulerBilinear period hq L hL (fun i ↦ C i t) (z t+e) (z t+e) -
          eulerBilinear period hq L hL (fun i ↦ C i t) (z t) (z t))) := by
  change -(projectedSourceOperator period (K t) κ m c hc (hpos t)
    (r t + linearize (eulerBilinear period hq L hL (fun i ↦ C i t))
      ((C₀ t).comp (truncateOperator period q)) (z t) e +
      eulerBilinear period hq L hL (fun i ↦ C i t) e e)) = _
  congr 2
  simp only [linearize_apply, map_add, add_apply, ContinuousLinearMap.comp_apply]
  abel

/-- The nonlinear correction source is divergence-free for every input. -/
theorem correction_source_gradient_zero
    (t : T) (e : SobolevSpace period (q + 1)) :
    gradientProjection period κ m (value period
      ((correctionCoefficients period hq G K κ m c hc hpos hG L hL C₀ C z r).apply t e)) = 0 := by
  rw [correction_source_identity]
  change gradientProjection period κ m
      (-value period (projectedSourceOperator period (K t) κ m c hc (hpos t) _)) = 0
  rw [map_neg, projectedSource_gradient_zero, neg_zero]

end Euler.CorrectionOperators
