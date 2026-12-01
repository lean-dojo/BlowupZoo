/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.AllOrder.Drift.Correction
public import Euler.Correction.AllOrder.Drift.Pressure.Basic
public import Euler.Correction.Equation.ResidualCancellation

/-!
# Residual cancellation for the all-order correction

The drift-aware budget constructs the correction. A separate input, `ApproximationResidual`, states
that the prescribed residual is the residual of the approximation with a given all-order pressure.
With that identity, the approximation plus the correction solves the zero-residual lifted equation
with the total pressure, keeps the prescribed initial field and the divergence constraint, and
differs from the approximation by the small correction. The statements concern the Sobolev paths
and coefficients of `Data`.

## Main definitions

* `Euler.AllOrderDriftCorrection.ApproximationResidual`
* `Euler.AllOrderDriftCorrection.Budget.correctedFieldTower`
* `Euler.AllOrderDriftCorrection.Budget.correctedPressureTower`

## Main results

* `Euler.AllOrderDriftCorrection.Budget.correctedFieldTower_hasDerivAt`
* `Euler.AllOrderDriftCorrection.Budget.correctedFieldTower_error_energy`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.AllOrderCorrectionData Euler.CorrectionAssembly Euler.CorrectionResidualCancellation
  Euler.VolterraConvolution Euler.SobolevCoefficientPressure Euler.GevreyMetricEstimate

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The prescribed residual is the residual of the approximation with this all-order pressure. -/
structure ApproximationResidual (hT : 0 < T) (A : Data period T) where
  /-- The approximate pressure gradient, with coherent Sobolev realizations. -/
  pressure : FieldTower period T
  /-- The approximate pressure belongs to the same lifted gradient space. -/
  gradient : ∀ t, pressure.field t ∈ gradientSpace period A.κ A.direction
  /-- The residual identity holds at every finite construction order. -/
  equation : ∀ (q : ℕ) (hq : 6 ≤ q) t (ht : t ∈ Ioo 0 T),
    HasDerivAt (extendPath T hT.le (A.approximation.realization q))
      (A.residual.realization q ⟨t, ht.1.le, ht.2.le⟩ -
        nonlinearity period (A.atOrder period q) hq ⟨t, ht.1.le, ht.2.le⟩
          (A.approximation.realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
        coefficientSobolevOperator period (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          (pressure.realization q ⟨t, ht.1.le, ht.2.le⟩)) t

/-- The approximation plus the constructed correction, in every order. -/
@[expose] def Budget.correctedFieldTower (B : Budget period hT A) : FieldTower period T where
  field := A.approximation.field + B.commonPath period
  realization q := A.approximation.realization q + (B.fieldTower period).realization q
  value_eq q t := by
    change value period (A.approximation.realization q t) +
      value period ((B.fieldTower period).realization q t) =
        A.approximation.field t + B.commonPath period t
    exact congrArg₂ (· + ·) (A.approximation.value_eq q t)
      ((B.fieldTower period).value_eq q t)

/-- The total pressure: the approximate pressure plus the signed correction pressure, at every
order. -/
@[expose] def Budget.correctedPressureTower (B : Budget period hT A)
    (R : ApproximationResidual period hT A) : FieldTower period T where
  field := R.pressure.field + (B.pressureTower period).field
  realization q := R.pressure.realization q + (B.pressureTower period).realization q
  value_eq q t := by
    change value period (R.pressure.realization q t) +
      value period ((B.pressureTower period).realization q t) =
        R.pressure.field t + (B.pressureTower period).field t
    rw [R.pressure.value_eq, (B.pressureTower period).value_eq]

/-- The corrected field has the prescribed initial field at every order. -/
theorem Budget.correctedFieldTower_initial (B : Budget period hT A) (q : ℕ) :
    (B.correctedFieldTower period).realization q ⟨0, le_rfl, hT.le⟩ =
      A.approximation.realization q ⟨0, le_rfl, hT.le⟩ := by
  change A.approximation.realization q ⟨0, le_rfl, hT.le⟩ +
    (B.fieldTower period).realization q ⟨0, le_rfl, hT.le⟩ = _
  rw [B.fieldTower_initial period, add_zero]

/-- Addition preserves the closed lifted divergence constraint. -/
theorem Budget.correctedFieldTower_divergence (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) :
    (B.correctedFieldTower period).field t ∈ divergenceFreeSpace period A.κ A.direction :=
  (divergenceFreeSpace period A.κ A.direction).add_mem
    (B.divergence t) (B.commonPath_divergence period t)

/-- The total pressure remains a lifted gradient. -/
theorem Budget.correctedPressureTower_gradient (B : Budget period hT A)
    (R : ApproximationResidual period hT A) (t : Icc (0 : ℝ) T) :
    (B.correctedPressureTower period R).field t ∈ gradientSpace period A.κ A.direction :=
  (gradientSpace period A.κ A.direction).add_mem (R.gradient t)
    ((B.family period).commonPressure_gradient period t)

/-- The corrected field differs from the approximation by the correction, so both energy bounds
hold for the difference at every external cutoff. -/
theorem Budget.correctedFieldTower_error_energy (B : Budget period hT A)
    (P : ℕ) (t : Icc (0 : ℝ) T) :
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.correctedFieldTower period).realization ((P+6)+1) t -
          A.approximation.realization ((P+6)+1) t) ≤
      2*(B.spatial (P+6) (by omega)).full.residual*
        Real.exp (3*B.growthCoefficient*t.val) ∧
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.correctedFieldTower period).realization ((P+6)+1) t -
          A.approximation.realization ((P+6)+1) t) ≤ B.delta/2 := by
  have heq : (B.correctedFieldTower period).realization ((P+6)+1) t -
      A.approximation.realization ((P+6)+1) t =
      (B.fieldTower period).realization ((P+6)+1) t := by
    change (A.approximation.realization ((P+6)+1) t +
      (B.fieldTower period).realization ((P+6)+1) t) -
      A.approximation.realization ((P+6)+1) t = _
    abel
  rw [heq]
  exact B.fieldTower_energy period P t

/-- The input residual identity and the proved correction equation give the
zero-residual nonlinear equation, with the total pressure. -/
theorem Budget.correctedFieldTower_hasDerivAt (B : Budget period hT A)
    (R : ApproximationResidual period hT A) (q : ℕ) (hq : 6 ≤ q)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.correctedFieldTower period).realization q))
      (-nonlinearity period (A.atOrder period q) hq ⟨t, ht.1.le, ht.2.le⟩
        ((B.correctedFieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
        coefficientSobolevOperator period (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          ((B.correctedPressureTower period R).realization q ⟨t, ht.1.le, ht.2.le⟩)) t := by
  have he := B.fieldTower_hasDerivAt_pressure period q hq t ht
  have hz := R.equation q hq t ht
  have hcancel := residual_cancellation period (A.atOrder period q) hq
    ⟨t, ht.1.le, ht.2.le⟩
    ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩)
    (R.pressure.realization q ⟨t, ht.1.le, ht.2.le⟩)
  have hsum := (hz.add he).congr_deriv hcancel
  have hp := B.pressure_eq_realization period q hq ⟨t, ht.1.le, ht.2.le⟩
  rw [B.solution_eq_realization period q hq] at hp
  rw [hp] at hsum
  exact hsum

end Euler.AllOrderDriftCorrection
