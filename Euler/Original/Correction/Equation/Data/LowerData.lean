/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Energy.Evolution.Time

/-!
# Lower-order correction data

Restricting correction data by one Sobolev order keeps the same coefficients and background. Along a
continuous Sobolev solution, the nonlinear raw source, the projected mild forcing and the signed
coercive pressure are continuous paths of the lower equation. The lower raw source is the
restriction used by the Bochner source, and the pressure path lies in the lifted gradient space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionLowerData

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.SobolevCoefficientPressure Euler.CorrectionOperators
  Euler.QuadraticSource Euler.TimeCorrectionSource Euler.GevreyOrderZero
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The same correction coefficients and background restricted by one Sobolev order. -/
@[expose] def lowerData {q : ℕ} {T : ℝ} (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t))) :
    CorrectionData period q (Icc (0 : ℝ) T) where
  κ := D.κ
  direction := D.direction
  scale_bound := D.scale_bound
  direction_bound := D.direction_bound
  metric := ⟨D.metric.coefficient, KG, hG⟩
  coercivity := D.coercivity
  coercivity_pos := D.coercivity_pos
  metric_pos := D.metric_pos
  linear := ⟨D.linear.coefficient, KL, hL⟩
  quadratic i := ⟨(D.quadratic i).coefficient, KQ i, hQ i⟩
  approximation :=
      (truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) D.approximation
  residual := (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) D.residual

/-- The nonlinear raw source along a continuous Sobolev path is continuous. -/
@[expose] def rawPath {q : ℕ} (hq : 6 ≤ q) {T : ℝ} (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  ⟨fun t ↦ D.rawSource period hq t (e t),
    (((D.coefficients period hq).forcing.continuous.add
      ((D.coefficients period hq).linear.continuous.clm_apply e.continuous)).add
      (((D.coefficients period hq).quadratic.continuous.clm_apply e.continuous).clm_apply
            e.continuous))⟩

/-- The projected nonlinear mild forcing along the continuous solution. -/
@[expose] def forcingPath {q : ℕ} (hq : 6 ≤ q) {T : ℝ} (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  ⟨fun t ↦ (D.coefficients period hq).apply t (e t),
    ((D.coefficients period hq).projection.continuous.clm_apply
          (rawPath period hq D e).continuous).neg⟩

/-- The signed coercive pressure along the continuous solution is continuous. -/
@[expose]
def pressurePath {q : ℕ} (hq : 6 ≤ q) {T : ℝ} (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  ⟨fun t ↦ D.pressure period hq t (e t),
    ((positivePressurePath period T D.metric D.κ D.direction D.coercivity D.coercivity_pos
            D.metric_pos).continuous.clm_apply
      (rawPath period hq D e).continuous).neg⟩

/-- The lower raw source is the restriction used by the constructed Bochner
source. -/
theorem rawPath_lower {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e t =
      lowerRawValue period hq T (Euler.SobolevTransport.velocityComponents D.κ D.direction)
        (Euler.SobolevTransport.velocityComponents_norm D.κ D.direction
            D.scale_bound D.direction_bound)
        D.linear D.quadratic KL KQ D.approximation D.residual e t :=
  correctionData_rawSource_split period (lowerData period D KG KL KQ hG hL hQ) hq t (e t)

/-- The continuous pressure path lies in the lifted gradient space at every time. -/
theorem pressurePath_gradient {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    value period (pressurePath period hq D e t) ∈ gradientSpace period D.κ D.direction :=
  D.pressure_mem_gradient period hq t (e t)

end Euler.CorrectionLowerData
