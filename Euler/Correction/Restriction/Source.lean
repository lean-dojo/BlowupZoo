/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Compatibility.Nonlinear
import Euler.Analysis.Volterra.FixedPoint

public import Euler.Correction.Equation.Data.LowerData
public import Euler.Correction.Mild.WordEquation

/-!
# The correction source across Sobolev orders

Sobolev restriction commutes with the quadratic transport field, with the nonlinear raw source and
with the projected mild source. The source of the correction equation is therefore the same at all
compatible Sobolev orders, and the truncation of a viscous mild solution at order `q + 1` is the
mild solution of the lower data (`truncate_quadraticDuhamel`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionSourceRestriction

open Set Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.SobolevCoefficientPressure Euler.SobolevTransport
  Euler.AsymmetricTransport
  Euler.SobolevNonlinearCompatibility Euler.SobolevCorrectionCompatibility Euler.CorrectionOperators
  Euler.CorrectionLowerData Euler.GevreyOrderZero Euler.QuadraticSource Euler.SobolevHeat
  Euler.VolterraConvolution Euler.MildWordEquation
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The quadratic transport field restricts to the same lower-order transport. -/
theorem truncate_transport {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period ((q + 1) + 1)) :
    truncateOperator period q (transportBilinear period (by omega : 6 ≤ q+1) L hL u v) =
      transportBilinear period hq L hL (truncateOperator period (q + 1) u)
        (truncateOperator period (q + 1) v) := by
  have h := restrict_asymmetricTransport period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1)
    L hL (truncateOperator period (q+1) u) v
  rw [asymmetricTransport_eq period (by omega : 6 ≤ q+1) L hL u v] at h
  exact h.trans (asymmetricTransport_eq period hq L hL
    (truncateOperator period (q+1) u) (truncateOperator period (q+1) v))

/-- Restricting the nonlinear raw source gives the raw source of the lower data. -/
theorem truncate_rawSource {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (t : Icc (0 : ℝ) T) (u : SobolevSpace period ((q + 1) + 1)) :
    truncateOperator period q (D.rawSource period (by omega : 6 ≤ q+1) t u) =
      (lowerData period D KG KL KQ hG hL hQ).rawSource period hq t
        (truncateOperator period (q + 1) u) := by
  let L := velocityComponents D.κ D.direction
  have hL1 := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  have ht := truncate_transport period hq L hL1 (D.approximation t+u) u
  have hf := restrict_orderZeroSource period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1)
    L hL1 (D.linear.coefficient t) (D.linear.jet t) (KL t) (fun i ↦ (D.quadratic i).coefficient t)
    (fun i ↦ (D.quadratic i).jet t) (fun i ↦ KQ i t) (D.approximation t) (D.residual t)
    (truncateOperator period (q+1) u)
  rw [correctionData_rawSource_split period D (by omega : 6 ≤ q+1),map_add]
  rw [correctionData_rawSource_split period (lowerData period D KG KL KQ hG hL hQ) hq]
  exact congrArg₂ (fun x y : SobolevSpace period q ↦ x+y) ht hf

/-- The projected nonlinear mild source commutes with Sobolev restriction. -/
theorem truncate_source {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (t : Icc (0 : ℝ) T) (u : SobolevSpace period ((q + 1) + 1)) :
    truncateOperator period q ((D.coefficients period (by omega : 6 ≤ q+1)).apply t u) =
      ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply t
        (truncateOperator period (q + 1) u) := by
  change truncateOperator period q (-projectedSourceOperator period (D.metric.jet t) D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period (by omega : 6 ≤ q+1) t u)) =
    -projectedSourceOperator period (KG t) D.κ D.direction D.coercivity
        D.coercivity_pos (D.metric_pos t)
      ((lowerData period D KG KL KQ hG hL hQ).rawSource period hq t
            (truncateOperator period (q + 1) u))
  rw [map_neg]
  have hp := restrict_projectedSource period (by omega : q ≤ q+1) (D.metric.jet t) (KG t)
    D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t)
        (D.rawSource period (by omega : 6 ≤ q + 1) t u)
  exact (congrArg Neg.neg hp).trans
    (congrArg
          (fun v ↦
            -projectedSourceOperator period (KG t) D.κ D.direction D.coercivity
                  D.coercivity_pos (D.metric_pos t) v)
      (truncate_rawSource period hq D KG KL KQ hG hL hQ t u))

/-- The truncation of a viscous mild solution at order `q + 1` is the mild solution of the lower
data, started from the truncated datum. -/
theorem truncate_quadraticDuhamel {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν) {S T : ℝ}
    (hT : 0 ≤ T) (hTS : T ≤ S) (D : CorrectionData period (q + 1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (u₀ : SobolevSpace period ((q + 1) + 1))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hsol : ∀ t, u t = quadraticDuhamel period ν hν hT hTS
      (D.coefficients period (by omega : 6 ≤ q + 1)) u₀ u t) (t : Icc (0 : ℝ) T) :
    truncateOperator period (q + 1) (u t) =
      quadraticDuhamel period ν hν hT hTS
        ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq)
        (truncateOperator period (q + 1) u₀)
        ((truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u) t := by
  let C := (D.coefficients period (by omega : 6 ≤ q + 1)).comp (timeInclusion hTS)
  refine (truncate_mild period ν hν T hT u₀ (pathNonlinearity T C.apply C.continuous u) u hsol
    t).trans ?_
  unfold quadraticDuhamel
  refine congrArg (fun x ↦ heatOperator period (q + 1) (2 * ν * t.val).toNNReal
    (truncateOperator period (q + 1) u₀) + x) ?_
  apply intervalIntegral.integral_congr
  intro r _
  exact congrArg (heatKernel period q ν hν r)
    (truncate_source period hq D KG KL KQ hG hL hQ
      (timeInclusion hTS (projIcc 0 T hT (t.val - r))) (u (projIcc 0 T hT (t.val - r))))

end Euler.CorrectionSourceRestriction
