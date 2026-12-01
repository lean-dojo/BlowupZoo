/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Drift.Correction.Bootstrap
import Euler.Correction.Limit.Continuation
import Euler.Correction.Restriction.Source
import Euler.Analysis.Gevrey.Weights
import Euler.Analysis.Gevrey.Norms.Path

/-!
# Global viscous Gevrey corrections

The bootstrap in §3.6 closes uniformly in the viscosity and the derivative cutoff, so it
applies to every partial solution of the viscous correction equation with the same
quantitative shrinking-radius estimate. The viscous equation is solved one Sobolev order above
the energy estimate, in `H^{q+2}`: the truncation of a partial solution to `H^{q+1}` is a mild
solution of the lower equation with a continuous representative one order higher, so the energy
inequality holds for it and bounds its `H^{q+1}` norm uniformly in the viscosity. The quadratic
part of the source is tame, so this bound continues the solution in `H^{q+2}`
(`Euler.CorrectionContinuation.exists_global_correction_of_truncate_bound`). The truncation of the
resulting solution is the viscous correction on the whole interval `[0, S]`, from concrete
coefficient and residual bounds. The paper continues in `H^{q+1}` and takes the extra derivative
from heat maximal regularity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.DriftPartialCorrectionBootstrap

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionLowerData Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants
  Euler.CorrectionBudgetRestriction Euler.CorrectionContinuation Euler.GevreyMetricEstimate
  Euler.QuadraticSource Euler.CorrectionSourceRestriction
open Euler.DriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The truncation of every partial solution of the next order inherits the same quantitative
shrinking-radius estimate from the fixed global data. -/
private theorem partial_correction_bootstrap {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 ≤ S)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (R : C(Icc (0 : ℝ) S, ℝ))
    (B : Budget period (by omega : 6 ≤ q + 1) D N R) (K : MetricBudget period S hS D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hρ0 : 0 < ρ0)
    (hdecay : 2 * C * (B.drift + Δ) * S ≤ ρ0 / 2) (hscale : ρ0 * B.full.Rc ≤ 1)
    (hsmall : 2 * B.full.residual * Real.exp (3 * C * S) ≤ Δ / 2)
    (hR : ∀ t, R t = ρ0 - 2 * C * (B.drift + Δ) * t.val)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
    (E : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hsol : ∀ t, E t = quadraticDuhamel period ν hν hT hTS
      (D.coefficients period (by omega : 6 ≤ q + 1)) 0 E t) :
    ∀ t : Icc (0 : ℝ) T,
      energyNorm period N hN (R (timeInclusion hTS t))
          (K.operatorPath period (timeInclusion hTS t)) (truncateOperator period (q + 1) (E t))
        ≤ 2 * B.full.residual * Real.exp (3 * C * t.val) ∧
      energyNorm period N hN (R (timeInclusion hTS t)) (K.operatorPath period (timeInclusion hTS t))
          (truncateOperator period (q + 1) (E t)) ≤ Δ / 2 := by
  let f := timeInclusion hTS
  let Dt := D.comp period f
  let Bt := Euler.DriftCorrectionBudget.Budget.restrict period B hTS
  let Kt := Euler.CorrectionBudgetRestriction.MetricBudget.restrict period K hT hTS
  let Rt := R.comp f
  let Rd : C(Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ (-2 * C * (B.drift + Δ))
  let e := (truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) E
  have hCp : 0 < C := (combinedConstant_pos period B.full K).trans_le hC
  have hB0 := B.drift_nonneg
  have hr := B.full.residual_pos
  have hdecayT : 2 * C * (B.drift + Δ) * T ≤ ρ0 / 2 :=
    (mul_le_mul_of_nonneg_left hTS (by positivity : 0 ≤ 2 * C * (B.drift + Δ))).trans hdecay
  have hsmallT : 2 * B.full.residual * Real.exp (3 * C * T) ≤ Δ / 2 := by
    apply le_trans _ hsmall
    gcongr
  have hlow : ∀ t, e t = quadraticDuhamel period ν hν hT hTS
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t := by
    intro t
    have h := truncate_quadraticDuhamel period hq ν hν hT hTS D KG KL KQ hGq hLq hQq 0 E hsol t
    simp only [map_zero] at h
    exact h
  have he := correction_mild_divergenceFree period hq ν hν hT hTS
    (lowerData period D KG KL KQ hGq hLq hQq) e hlow
  have ht := Euler.DriftCorrectionBootstrap.correction_mild_bootstrap period hq T hT Dt
    (fun t ↦ KG (f t)) (fun t ↦ KL (f t)) (fun i t ↦ KQ i (f t))
    (hGq.comp f.continuous) (hLq.comp f.continuous) (fun i ↦ (hQq i).comp f.continuous)
    (hG.comp f.continuous) N hN Rt Rd Bt Kt C Δ ρ0 hC hΔ hΔ1 hρ0
    hdecayT hscale hsmallT (fun t ↦ hR (f t)) (fun _ ↦ rfl) ν hν hν1 e
    (fun t ↦ hlow t) E (fun _ ↦ rfl) (fun t ↦ hz (f t)) he
  exact ht

end Euler.DriftPartialCorrectionBootstrap

end

end

section

/-! Global-in-time viscous correction from concrete Gevrey coefficient and residual budgets. -/

noncomputable section

namespace Euler.DriftGlobalGevreyCorrection

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionLowerData Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants
  Euler.DriftPartialCorrectionBootstrap Euler.CorrectionContinuation Euler.GevreyMetricEstimate
  Euler.GevreyPathNorm Euler.EnergyMetricPaths Euler.QuadraticSource Euler.PacketWeights
  Euler.CorrectionSourceRestriction
open Euler.DriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Concrete coefficient and residual bounds yield a viscous correction throughout the prescribed
interval. The correction is the truncation of the mild solution in `H^{q+2}`. The proof establishes
the a priori energy estimate for the truncation of every partial solution and continues the
solution from the resulting bound in `H^{q+1}`. -/
theorem exists_global_gevrey_correction {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (hNfull : q + 1 ≤ N + 6) (R : C(Icc (0 : ℝ) S, ℝ))
    (B : Budget period (by omega : 6 ≤ q + 1) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hρ0 : 0 < ρ0)
    (hdecay : 2 * C * (B.drift + Δ) * S ≤ ρ0 / 2) (hscale : ρ0 * B.full.Rc ≤ 1)
    (hsmall : 2 * B.full.residual * Real.exp (3 * C * S) ≤ Δ / 2)
    (hR : ∀ t, R t = ρ0 - 2 * C * (B.drift + Δ) * t.val)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : C(Icc (0 : ℝ) S, SobolevSpace period (q + 1)),
      e ⟨0, le_rfl, hS.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      (∀ t, e t = quadraticDuhamel period ν hν hS.le le_rfl
        ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) ∧
      (∀ t, energyNorm period N hN (R t) (K.operatorPath period t) (e t)
          ≤ 2 * B.full.residual * Real.exp (3 * C * t.val) ∧
        energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ Δ / 2) ∧
      ‖e‖ ≤ metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N := by
  let δ := min (ρ0 / 2) 1
  let M := metricAmplification K.c * (Δ / 2) / weight δ N
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have ha : 0 ≤ metricAmplification K.c :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (metricAmplification_one_le K.c_pos)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg ha (by positivity)) (weight_pos hδ N).le
  have hCp : 0 < C := (combinedConstant_pos period B.full K).trans_le hC
  have hcoef : 0 ≤ 2 * C * (B.drift + Δ) := by have := B.drift_nonneg; positivity
  have hrad (t : Icc (0 : ℝ) S) : δ ≤ R t := by
    rw [hR t]
    apply (min_le_left (ρ0 / 2) 1).trans
    have hm := mul_le_mul_of_nonneg_left t.property.2 hcoef
    linarith
  have henergy : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (E : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1))),
      (∀ t, E t = quadraticDuhamel period ν hν hT hTS
        (D.coefficients period (by omega : 6 ≤ q + 1)) 0 E t) →
      ∀ t : Icc (0 : ℝ) T,
        energyNorm period N hN (R (timeInclusion hTS t))
            (K.operatorPath period (timeInclusion hTS t)) (truncateOperator period (q + 1) (E t))
          ≤ 2 * B.full.residual * Real.exp (3 * C * t.val) ∧
        energyNorm period N hN (R (timeInclusion hTS t))
            (K.operatorPath period (timeInclusion hTS t)) (truncateOperator period (q + 1) (E t))
          ≤ Δ / 2 :=
    fun T hT hTS E hsol ↦
      Euler.DriftPartialCorrectionBootstrap.partial_correction_bootstrap period hq S hS.le D KG KL
        KQ hGq hLq hQq hG N hN R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR ν hν hν1 hz
        T hT hTS E hsol
  have hnorm : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (E : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1))),
      (∀ t, E t = quadraticDuhamel period ν hν hT hTS
        (D.coefficients period (by omega : 6 ≤ q + 1)) 0 E t) →
      ‖(truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) E‖ ≤ M := by
    intro T hT hTS E hsol
    apply norm_le_of_energy_bound period N hN hNfull T (R.comp (timeInclusion hTS))
      ((K.operatorPath period).comp (timeInclusion hTS))
      ((truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) E)
      K.c δ (Δ / 2) K.c_pos hδ hδ1 (by positivity)
      (fun t ↦ hrad (timeInclusion hTS t))
          (fun t ↦ K.operator_coercive period (timeInclusion hTS t))
    intro t
    rw [energyPath_apply]
    exact (henergy T hT hTS E hsol t).2
  obtain ⟨E, hi, hd, hsol⟩ := exists_global_correction_of_truncate_bound period
    (by omega : 6 ≤ q + 1) ν hν S hS M hM D
    (fun T hT hTS E hsol t ↦ (ContinuousMap.norm_coe_le_norm
      ((truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) E) t).trans
        (hnorm T hT hTS E hsol))
  refine ⟨(truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) S) E, ?_, hd, ?_,
    henergy S hS.le le_rfl E hsol, hnorm S hS.le le_rfl E hsol⟩
  · exact (congrArg (truncateOperator period (q + 1)) hi).trans (map_zero _)
  · intro t
    have h := truncate_quadraticDuhamel period hq ν hν hS.le le_rfl D KG KL KQ hGq hLq hQq 0 E
      hsol t
    simp only [map_zero] at h
    exact h

end Euler.DriftGlobalGevreyCorrection

end

end
