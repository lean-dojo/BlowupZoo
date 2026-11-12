/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Restriction.Source
import Euler.Correction.Quadratic.SourceLimit
import Euler.Correction.Viscosity.Defect
import Euler.Correction.Viscosity.Cauchy
public import Euler.Correction.Viscous.PathDerivative
import Euler.Analysis.Calculus.IntegralPathLimit
import Euler.Analysis.Sobolev.Limits.PathLimits
import Euler.Correction.Viscous.SourcePathLimit

/-!
# The inviscid limit of the correction

The time derivative of a high-order viscous mild correction is the viscous term plus the nonlinear
source of the lower-order data, for the L² value and for the whole path. A bounded viscous family
that converges one Sobolev order lower therefore solves the inviscid correction equation in the
limit, since the nonlinear source restricts across orders.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionLimitDerivative

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.CylinderSobolev Euler.SpatialSobolevInverse
  Euler.CorrectionOperators Euler.SobolevCoefficientPressure Euler.CorrectionLowerData
  Euler.CorrectionSourceRestriction Euler.QuadraticSource Euler.QuadraticSourceLimit
  Euler.ViscosityDefect Euler.ViscosityCauchy Euler.VolterraConvolution Euler.MildEquationBridge
  Euler.SobolevHeatGenerator
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- At an interior time, the L² value of a high-order mild correction has derivative `ν Δu` plus the
lower-order nonlinear source. -/
theorem lower_mild_value_derivative {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (ν : ℝ) (hν : 0 < ν) (u : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hsol : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl
      (D.coefficients period (by omega : 6 ≤ q + 1)) 0 u t)
    (r : ℝ) (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun x ↦ value period (extendPath T hT u x))
      (ν • laplacianEvaluation period ((q+1)+1) (by omega) (u ⟨r,hr.1.le,hr.2.le⟩) +
        value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
          ⟨r,hr.1.le,hr.2.le⟩ (truncateOperator period (q+1) (u ⟨r,hr.1.le,hr.2.le⟩)))) r := by
  let τ : Icc (0 : ℝ) T := ⟨r,hr.1.le,hr.2.le⟩
  have hx := viscous_mild_hasDerivAt period (by omega : 2 ≤ q+1) ν hν T hT 0
    (D.coefficients period (by omega : 6 ≤ q+1)).apply
    (D.coefficients period (by omega : 6 ≤ q+1)).continuous u hsol r hr
  have hs :=
      congrArg (value period (q := q)) (truncate_source period hq D KG KL KQ hG hL hQ τ (u τ))
  rw [value_truncateOperator] at hs
  apply hx.congr_deriv
  exact congrArg (fun v ↦ ν • laplacianEvaluation period ((q+1)+1) (by omega) (u τ)+v) hs

end Euler.CorrectionLimitDerivative

/-! ### The viscous derivative through the lower-order source -/

namespace Euler.CorrectionLimitPathDerivative

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.CylinderSobolev Euler.SpatialSobolevInverse
  Euler.CorrectionOperators Euler.SobolevCoefficientPressure Euler.CorrectionLowerData
  Euler.CorrectionSourceRestriction Euler.QuadraticSource Euler.QuadraticSourceLimit
  Euler.ViscosityDefect Euler.ViscosityCauchy Euler.VolterraConvolution Euler.MildEquationBridge
  Euler.SobolevHeatGenerator
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The same derivative identity for the extended L² path, with the viscous defect in place of
`ν Δu`. -/
private theorem lower_mild_path_derivative {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (ν : ℝ) (hν : 0 < ν) (u : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hsol : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl
      (D.coefficients period (by omega : 6 ≤ q + 1)) 0 u t)
    (r : ℝ) (hr : r ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT (valuePath period T u))
      (extendPath T hT (viscousDefect period (by omega : 2 ≤ (q+1)+1) ν T u +
        valuePath period T
          (sourcePath ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq)
          ((truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u))) r) r := by
  exact Euler.ViscousPathDerivative.hasDerivAt_path period (by omega : 2 ≤ (q+1)+1) ν T hT u
    (sourcePath ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq)
      ((truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)) r hr
    (Euler.CorrectionLimitDerivative.lower_mild_value_derivative period hq T hT D KG KL KQ hG hL
          hQ ν hν u hsol r hr)

end Euler.CorrectionLimitPathDerivative

/-! ### The inviscid equation in the limit -/

namespace Euler.CorrectionLimitEquation

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.CylinderSobolev Euler.SpatialSobolevInverse
  Euler.CorrectionOperators Euler.SobolevCoefficientPressure Euler.CorrectionLowerData
  Euler.CorrectionSourceRestriction Euler.QuadraticSource Euler.QuadraticSourceLimit
  Euler.IntegralPathLimit Euler.ViscosityDefect Euler.ViscosityCauchy Euler.VolterraConvolution
  Euler.MildEquationBridge Euler.SobolevHeatGenerator Euler.CorrectionLimitPathDerivative
  Euler.ViscousPathDerivative Euler.ViscousSourcePathLimit
open Core.IntervalPath (integralOperator integral_equation_of_hasDerivAt)
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A bounded viscous family converging one Sobolev order lower solves the inviscid
correction equation at the limit. -/
theorem correction_limit_equation {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (M : ℝ) (huM : ∀ n, ‖u n‖ ≤ M)
    (hconv :
      Filter.Tendsto
      (fun n ↦ (truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      Filter.atTop (𝓝 e))
    (hsol : ∀ n t, u n t = quadraticDuhamel period (viscositySequence n)
      (viscositySequence_pos n) hT le_rfl
      (D.coefficients period (by omega : 6 ≤ q + 1)) 0 (u n) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ value period (extendPath T hT e r))
      (value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
        ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t := by
  let Dlow := lowerData period D KG KL KQ hG hL hQ
  let g := valuePath period T (sourcePath (Dlow.coefficients period hq) e)
  let f := fun n ↦ viscousSourcePath period (by omega : 2 ≤ (q+1)+1)
    (viscositySequence n) T (Dlow.coefficients period hq) (u n)
  have hf : Filter.Tendsto f Filter.atTop (𝓝 g) :=
    viscousSourcePath_tendsto period (by omega : 2 ≤ (q+1)+1) T
      (Dlow.coefficients period hq) u e M huM hconv
  have huval := valuePath_tendsto_of_truncate period T u e hconv
  have hd : ∀ n r, r ∈ Ioo 0 T → HasDerivAt (extendPath T hT (valuePath period T (u n)))
      (extendPath T hT (f n) r) r := by
    intro n r hr
    exact lower_mild_path_derivative period hq T hT D KG KL KQ hG hL hQ
      (viscositySequence n) (viscositySequence_pos n) (u n) (hsol n) r hr
  have heq : ∀ τ, valuePath period T e τ = valuePath period T e ⟨0,le_rfl,hT⟩ +
      integralOperator hT 0 τ.val g :=
    integral_equation_limit T hT (fun n ↦ valuePath period T (u n)) f
        (valuePath period T e) g huval hf
      (fun n ↦ integral_equation_of_hasDerivAt hT (valuePath period T (u n)) (f n) (hd n))
  have hder := hasDerivAt_of_integral_equation T hT (valuePath period T e) g heq t ht
  change HasDerivAt (fun r ↦ value period (extendPath T hT e r))
    (value period ((Dlow.coefficients period hq).apply (projIcc 0 T hT t) (e (projIcc 0 T hT t))))
        t at hder
  rw [projIcc_of_mem hT ⟨ht.1.le,ht.2.le⟩] at hder
  exact hder

end Euler.CorrectionLimitEquation
