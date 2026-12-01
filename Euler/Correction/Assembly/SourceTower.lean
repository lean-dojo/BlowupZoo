/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Correction.Inviscid.SobolevEvolution

public import Euler.Correction.AllOrder.Drift.Correction

/-!
# Source and time-derivative towers

The nonlinear raw sources of a finite family restrict across orders, so they form one field
tower. The signed pressure equation defines a second tower, which is the time derivative of the
common correction at every interior time. The same towers are specialized to drift-aware budgets.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionAssembly

open Set Euler.CylinderSobolevSpace Euler.AllOrderCorrectionData Euler.CorrectionOperators
  Euler.SobolevCoefficientPressure Euler.InviscidSobolevEvolution

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- Every finite raw source represents the base raw source at order six. -/
private theorem FiniteFamily.rawSourcePath_value_base (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.rawSourcePath period q hq t) =
      value period (F.rawSourcePath period 6 le_rfl t) := by
  exact Nat.le_induction (motive := fun n hn ↦ value period (F.rawSourcePath period n hn t) =
      value period (F.rawSourcePath period 6 le_rfl t)) rfl
    (fun n hn ih ↦ (F.rawSourcePath_value_succ period C n hn t).trans ih) q hq

/-- One source field, represented continuously at every finite order. -/
@[expose] def FiniteFamily.rawSourceTower (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) : FieldTower period T where
  field := (valueOperator period 6).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (F.rawSourcePath period 6 le_rfl)
  realization q := (restrictOperator period (by omega : q ≤ q+6)).compLeftContinuous ℝ
    (Icc (0 : ℝ) T) (F.rawSourcePath period (q+6) (by omega))
  value_eq q t := by exact F.rawSourcePath_value_base period C (q+6) (by omega) t

/-- Each finite raw source is the realization of the source tower at its order. -/
private theorem FiniteFamily.rawSourcePath_eq_realization (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    F.rawSourcePath period q hq t = (F.rawSourceTower period C).realization q t := by
  apply value_injective period
  exact (F.rawSourcePath_value_base period C q hq t).trans
    ((F.rawSourceTower period C).value_eq q t).symm

/-- The signed pressure equation defines a continuous all-order field. -/
@[expose] def FiniteFamily.timeDerivativeTower (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) : FieldTower period T where
  field := -(F.rawSourceTower period C).field -
    ⟨fun t ↦ (A.metric.coefficient t).operator (F.commonPressure period t),
      A.metric_continuous.clm_apply (F.commonPressure period).continuous⟩
  realization q := -(F.rawSourceTower period C).realization q -
    ⟨fun t ↦ coefficientSobolevOperator period (A.metric.jet q t)
        ((F.pressureTower period C).realization q t),
      (A.metric.continuous q).clm_apply ((F.pressureTower period C).realization q).continuous⟩
  value_eq q t := by
    change -value period ((F.rawSourceTower period C).realization q t) -
      value period (coefficientSobolevOperator period (A.metric.jet q t)
        ((F.pressureTower period C).realization q t)) = _
    rw [coefficientSobolevOperator_value, (F.rawSourceTower period C).value_eq,
      (F.pressureTower period C).value_eq]
    rfl

/-- The source returned by the constructed finite solver is the corresponding realization of the
common derivative field. -/
theorem FiniteFamily.source_eq_timeDerivativeTower (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    ((A.atOrder period q).coefficients period hq).apply t (F.solution q hq t) =
      (F.timeDerivativeTower period C).realization q t := by
  rw [CorrectionData.source_sobolev]
  change -F.rawSourcePath period q hq t -
    coefficientSobolevOperator period (A.metric.jet q t) (F.signedPressurePath period q hq t) = _
  rw [F.rawSourcePath_eq_realization period C q hq t,
    F.signedPressurePath_eq_realization period C q hq]
  rfl

end Euler.CorrectionAssembly

namespace Euler.AllOrderDriftCorrection

open Set Euler.CylinderSobolevSpace Euler.AllOrderCorrectionData Euler.CorrectionOperators
  Euler.VolterraConvolution Euler.CorrectionAssembly

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The time-derivative tower of the family built from a drift-aware budget. -/
@[expose] def Budget.timeDerivativeTower (B : Budget period hT A) : FieldTower period T :=
  (B.family period).timeDerivativeTower period (B.comparisonData period)

/-- The finite solver source is the realization of the time-derivative tower at each order. -/
theorem Budget.source_eq_timeDerivativeTower (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    ((A.atOrder period q).coefficients period hq).apply t
        ((B.fieldTower period).realization (q+1) t) =
      (B.timeDerivativeTower period).realization q t := by
  rw [← B.solution_eq_realization period q hq]
  exact (B.family period).source_eq_timeDerivativeTower period (B.comparisonData period) q hq t

/-- At every interior time, the derivative tower is the time derivative of the constructed common
correction. -/
theorem Budget.fieldTower_hasDerivAt_timeDerivativeTower (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.fieldTower period).realization q))
      ((B.timeDerivativeTower period).realization q ⟨t, ht.1.le, ht.2.le⟩) t := by
  simpa only [B.source_eq_timeDerivativeTower period q hq] using
    B.fieldTower_hasDerivAt period q hq t ht

end Euler.AllOrderDriftCorrection
