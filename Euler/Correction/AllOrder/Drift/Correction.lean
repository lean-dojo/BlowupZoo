/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Correction.Inviscid.SobolevEvolution
public import Euler.Correction.AllOrder.Drift.Finite
public import Euler.Correction.Assembly.Parity

/-!
# The smooth lifted correction from drift-aware budgets

The finite solutions of the drift-aware family agree under Sobolev restriction and so define one
common L² correction with realizations at every order. It has zero initial trace, satisfies the
closed divergence constraint and the projected nonlinear equation, and keeps both energy bounds.
Bounded evaluation fixes a representative that is jointly continuous, spatially smooth and pointwise
divergence free, with a jointly continuous first time derivative given by the raw source and the
signed pressure. Odd input data give an odd correction by uniqueness.

The finite solutions are `Budget.solution` from `Euler.Correction.AllOrder.Drift.Finite`. The
generic assembly of `Euler.Correction.Assembly` proves their compatibility from the equations and
uniqueness, without the full-velocity shrinking-radius assumption. Smoothness here means spatial
smoothness, with a jointly continuous representative and first time derivative.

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
  Euler.CorrectionOperators Euler.AllOrderCorrectionData Euler.CorrectionAssembly
  Euler.GevreyMetricEstimate Euler.VolterraConvolution Euler.InviscidSobolevEvolution
  Euler.MetricTransport Euler.SobolevPointEvaluation Euler.CylinderReflection
  Euler.SobolevCoefficientPressure

open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The common continuous L² correction constructed by the small-drift solver. -/
@[expose] def Budget.commonPath (B : Budget period hT A) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  (B.family period).commonPath period

/-- Every drift-aware finite solution represents this same common field. -/
theorem Budget.solution_value_common (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q)
    (t : Icc (0 : ℝ) T) :
    value period (B.solution period q hq t) = B.commonPath period t :=
  (B.family period).value_common period (B.comparisonData period) q hq t

/-- The common correction has zero initial trace. -/
private theorem Budget.commonPath_initial (B : Budget period hT A) :
    B.commonPath period ⟨0, le_rfl, hT.le⟩ = 0 :=
  (B.family period).commonPath_initial period

/-- The common correction satisfies the closed lifted divergence constraint. -/
theorem Budget.commonPath_divergence (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    B.commonPath period t ∈ divergenceFreeSpace period A.κ A.direction :=
  (B.family period).commonPath_divergence period t

/-- The common correction, with continuous Sobolev realizations at all orders. -/
@[expose] def Budget.fieldTower (B : Budget period hT A) : FieldTower period T :=
  (B.family period).fieldTower period (B.comparisonData period)

/-- Every Sobolev realization of the common correction has zero initial data. -/
theorem Budget.fieldTower_initial (B : Budget period hT A) (q : ℕ) :
    (B.fieldTower period).realization q ⟨0, le_rfl, hT.le⟩ = 0 := by
  apply value_injective period
  calc
    value period ((B.fieldTower period).realization q ⟨0, le_rfl, hT.le⟩) =
        (B.fieldTower period).field ⟨0, le_rfl, hT.le⟩ :=
      (B.fieldTower period).value_eq q ⟨0, le_rfl, hT.le⟩
    _ = 0 := B.commonPath_initial period
    _ = value period (0 : SobolevSpace period q) := rfl

/-- A finite drift-aware solution equals the common tower's realization at its order. -/
theorem Budget.solution_eq_realization (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) :
    B.solution period q hq = (B.fieldTower period).realization (q+1) :=
  (B.family period).solution_eq_realization period (B.comparisonData period) q hq

/-- Both quantitative finite-solver bounds hold for the common realization.
The radius and residual envelope are the drift-aware input budgets. -/
theorem Budget.fieldTower_energy (B : Budget period hT A) (P : ℕ) (t : Icc (0 : ℝ) T) :
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.fieldTower period).realization ((P+6)+1) t) ≤
      2*(B.spatial (P+6) (by omega)).full.residual*
        Real.exp (3*B.growthCoefficient*t.val) ∧
    energyNorm period P (by omega : P+6 ≤ (P+6)+1)
        (B.radius t) (B.metric.operatorPath period t)
        ((B.fieldTower period).realization ((P+6)+1) t) ≤ B.delta/2 := by
  rw [← B.solution_eq_realization period (P+6) (by omega)]
  exact B.solution_energy period (P+6) (by omega) P (by omega) (by omega) t

/-- The constructed finite solution has its time derivative in `H^q`. -/
private theorem Budget.solution_sobolev_hasDerivAt (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ truncateOperator period q
      (extendPath T hT.le (B.solution period q hq) r))
      (((A.atOrder period q).coefficients period hq).apply
        ⟨t, ht.1.le, ht.2.le⟩ (B.solution period q hq ⟨t, ht.1.le, ht.2.le⟩)) t :=
  sobolev_hasDerivAt period T hT.le ((A.atOrder period q).coefficients period hq)
    (B.solution period q hq) ((B.family period).equation q hq) t ht

/-- Every finite Sobolev realization of the common correction satisfies the projected nonlinear
evolution. -/
theorem Budget.fieldTower_hasDerivAt (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.fieldTower period).realization q))
      (((A.atOrder period q).coefficients period hq).apply
        ⟨t, ht.1.le, ht.2.le⟩
        ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩)) t := by
  have hs := B.solution_sobolev_hasDerivAt period q hq t ht
  rw [B.solution_eq_realization period q hq] at hs
  have hpath := (B.fieldTower period).truncate period q
  have heq : (fun r ↦ truncateOperator period q
      (extendPath T hT.le ((B.fieldTower period).realization (q+1)) r)) =
      extendPath T hT.le ((B.fieldTower period).realization q) := by
    funext r
    exact congrArg (fun f ↦ f (projIcc 0 T hT.le r)) hpath
  rw [heq] at hs
  exact hs

/-- The common realization's derivative is the raw source plus signed pressure. -/
theorem Budget.fieldTower_hasDerivAt_pressure (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le ((B.fieldTower period).realization q))
      (-(A.atOrder period q).rawSource period hq ⟨t, ht.1.le, ht.2.le⟩
          ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩) -
        coefficientSobolevOperator period (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          ((A.atOrder period q).pressure period hq ⟨t, ht.1.le, ht.2.le⟩
            ((B.fieldTower period).realization (q+1) ⟨t, ht.1.le, ht.2.le⟩))) t := by
  simpa only [CorrectionData.source_sobolev, Data.atOrder] using
    B.fieldTower_hasDerivAt period q hq t ht

/-- Canonical bounded evaluation fixes a pointwise representative of the correction. -/
@[expose] def Budget.pointField (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : ℝ^3 :=
  (B.family period).pointField period t x

/-- The pointwise correction is a representative of the constructed L² field. -/
theorem Budget.pointField_ae (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    (B.commonPath period t : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      B.pointField period t :=
  (B.family period).pointField_ae period t

/-- The canonical correction vanishes pointwise at the initial time. -/
theorem Budget.pointField_initial (B : Budget period hT A) (x : LiftDomain period) :
    B.pointField period ⟨0, le_rfl, hT.le⟩ x = 0 := by
  change pointEvaluation period x
    (restrictOperator period (by omega : 3 ≤ 7)
      ((B.family period).solution 6 le_rfl ⟨0, le_rfl, hT.le⟩)) = 0
  simp only [(B.family period).initial, map_zero]

/-- The canonical correction is jointly continuous in time and the cylinder point. -/
theorem Budget.pointField_joint_continuous (B : Budget period hT A) :
    Continuous (B.pointField period).uncurry :=
  (B.family period).pointField_joint_continuous period

/-- The common correction has a spatially smooth representative at every time. -/
theorem Budget.pointField_smooth (B : Budget period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (B.pointField period t) x) :=
  (B.family period).pointField_smooth period (B.comparisonData period) t x

/-- Odd input data give an odd common correction by the proved PDE uniqueness. -/
theorem Budget.commonPath_odd (B : Budget period hT A) (P : ParityData period A)
    (t : Icc (0 : ℝ) T) :
    -reflection period (B.commonPath period t) = B.commonPath period t :=
  (B.family period).commonPath_odd period (B.comparisonData period) P t

end Euler.AllOrderDriftCorrection
