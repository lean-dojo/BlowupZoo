/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Drift.Correction.Bootstrap
import Euler.Original.Correction.Limit.Continuation
import Euler.Analysis.Gevrey.Weights
import Euler.Original.Analysis.Gevrey.Norms.Path

/-!
# Global viscous Gevrey corrections

The bootstrap in §3.6 closes uniformly in the viscosity and the derivative cutoff, so it
applies to every partial solution of the viscous correction equation with the same
quantitative shrinking-radius estimate. Combined with continuation while the `H^q` norm
stays bounded, this produces a viscous correction on the whole interval `[0, S]` from
concrete coefficient and residual bounds.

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
  Euler.QuadraticSource
open Euler.DriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every partial solution inherits the same quantitative shrinking-radius estimate from the fixed
global data. -/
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
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t, e t = quadraticDuhamel period ν hν hT hTS
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) :
    ∀ t : Icc (0 : ℝ) T,
      energyNorm period N hN (R (timeInclusion hTS t))
          (K.operatorPath period (timeInclusion hTS t)) (e t)
        ≤ 2 * B.full.residual * Real.exp (3 * C * t.val) ∧
      energyNorm period N hN (R (timeInclusion hTS t)) (K.operatorPath period (timeInclusion hTS t))
          (e t) ≤ Δ / 2 := by
  let f := timeInclusion hTS
  let Dt := D.comp period f
  let Bt := Euler.DriftCorrectionBudget.Budget.restrict period B hTS
  let Kt := Euler.CorrectionBudgetRestriction.MetricBudget.restrict period K hT hTS
  let Rt := R.comp f
  let Rd : C(Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ (-2 * C * (B.drift + Δ))
  have hCp : 0 < C := (combinedConstant_pos period B.full K).trans_le hC
  have hB0 := B.drift_nonneg
  have hr := B.full.residual_pos
  have hdecayT : 2 * C * (B.drift + Δ) * T ≤ ρ0 / 2 :=
    (mul_le_mul_of_nonneg_left hTS (by positivity : 0 ≤ 2 * C * (B.drift + Δ))).trans hdecay
  have hsmallT : 2 * B.full.residual * Real.exp (3 * C * T) ≤ Δ / 2 := by
    apply le_trans _ hsmall
    gcongr
  have he := correction_mild_divergenceFree period hq ν hν hT hTS
    (lowerData period D KG KL KQ hGq hLq hQq) e hsol
  have ht := Euler.DriftCorrectionBootstrap.correction_mild_bootstrap period hq T hT Dt
    (fun t ↦ KG (f t)) (fun t ↦ KL (f t)) (fun i t ↦ KQ i (f t))
    (hGq.comp f.continuous) (hLq.comp f.continuous) (fun i ↦ (hQq i).comp f.continuous)
    (hG.comp f.continuous) N hN Rt Rd Bt Kt C Δ ρ0 hC hΔ hΔ1 hρ0
    hdecayT hscale hsmallT (fun t ↦ hR (f t)) (fun _ ↦ rfl) ν hν hν1 e
    (fun t ↦ hsol t) (fun t ↦ hz (f t)) he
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
open Euler.DriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Concrete coefficient and residual bounds yield a viscous correction throughout the prescribed
interval. The proof establishes the a priori energy estimate and the continuation bound. -/
theorem _root_.Euler.Original.exists_global_gevrey_correction {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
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
  have hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))),
      (∀ t, e t = quadraticDuhamel period ν hν hT hTS
        ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) → ‖e‖ ≤ M := by
    intro T hT hTS e hsol
    have hb :=
        Euler.DriftPartialCorrectionBootstrap.partial_correction_bootstrap period hq S hS.le D KG KL
        KQ hGq hLq hQq hG
      N hN R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR ν hν hν1 hz T hT hTS e hsol
    apply norm_le_of_energy_bound period N hN hNfull T (R.comp (timeInclusion hTS))
      ((K.operatorPath period).comp (timeInclusion hTS)) e K.c δ (Δ / 2) K.c_pos hδ hδ1
          (by positivity)
      (fun t ↦ hrad (timeInclusion hTS t))
          (fun t ↦ K.operator_coercive period (timeInclusion hTS t))
    intro t
    rw [energyPath_apply]
    exact (hb t).2
  obtain ⟨e, he, hi, hd, hsol⟩ := exists_global_correction_of_bound period hq ν hν S hS M hM
    (lowerData period D KG KL KQ hGq hLq hQq) hbound
  have hb :=
      Euler.DriftPartialCorrectionBootstrap.partial_correction_bootstrap period hq S
          hS.le D KG KL KQ
      hGq hLq hQq hG
    N hN R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR ν hν hν1 hz S hS.le le_rfl e hsol
  exact ⟨e, hi, hd, hsol, hb, he⟩

end Euler.DriftGlobalGevreyCorrection

end

end
