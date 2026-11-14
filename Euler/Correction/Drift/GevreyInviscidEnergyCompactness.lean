/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Correction.Limit.FamilyCompactness

import Euler.Analysis.Gevrey.Weights
public import Euler.Correction.Drift.Global.GevreyCorrection
public import Euler.Correction.Viscosity.Defect
import Euler.Analysis.Gevrey.Norms.Stability.StabilityBudget
import Euler.Analysis.Gevrey.Energy.FamilyCompactness
import Euler.Analysis.Gevrey.Energy.PathLimit

/-!
# Viscous approximations with a small drift

This is the compactness step of the proof of Lemma 3.3 (§3.6), in the form that keeps
the transport drift `b` separate from the full velocity. For a finite derivative cutoff it
produces a sequence of viscous corrections with `ν → 0`, uniform weighted energy bounds
and a viscous term `ν Δ e` that goes to zero uniformly. It then extracts the strong
inviscid limit and keeps both quantitative energy bounds at every retained cutoff.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.DriftViscousCorrectionFamily

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionLowerData Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants
  Euler.GevreyMetricEstimate Euler.QuadraticSource Euler.PacketWeights
  Euler.DriftGlobalGevreyCorrection Euler.ViscosityDefect
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The finite-cutoff correction has a viscosity approximation sequence with uniform energy control
and a uniformly vanishing viscous term. -/
private theorem exists_viscous_correction_family {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (hNfull : q + 1 ≤ N + 6) (R : C(Icc (0 : ℝ) S, ℝ))
    (B : Euler.DriftCorrectionBudget.Budget period (by omega : 6 ≤ q + 1) D N R)
    (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hρ0 : 0 < ρ0)
    (hdecay : 2 * C * (B.drift + Δ) * S ≤ ρ0 / 2) (hscale : ρ0 * B.full.Rc ≤ 1)
    (hsmall : 2 * B.full.residual * Real.exp (3 * C * S) ≤ Δ / 2)
    (hR : ∀ t, R t = ρ0 - 2 * C * (B.drift + Δ) * t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : ℕ → C(Icc (0 : ℝ) S, SobolevSpace period (q + 1)),
      (∀ n, (e n) ⟨0, le_rfl, hS.le⟩ = 0 ∧
        (∀ t, value period (e n t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        (∀ t, e n t =
            quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
          ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (e n) t) ∧
        (∀ t, energyNorm period N hN (R t) (K.operatorPath period t) (e n t)
            ≤ 2 * B.full.residual * Real.exp (3 * C * t.val) ∧
          energyNorm period N hN (R t) (K.operatorPath period t) (e n t) ≤ Δ / 2) ∧
        ‖e n‖ ≤ metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N) ∧
      Filter.Tendsto
          (fun n ↦ viscousDefect period (by omega : 2 ≤ q + 1) (viscositySequence n) S (e n))
        Filter.atTop (𝓝 0) := by
  have h :=
      fun n ↦ Euler.DriftGlobalGevreyCorrection.exists_global_gevrey_correction period hq S hS D KG
      KL KQ hGq hLq hQq hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR
    (viscositySequence n) (viscositySequence_pos n) (viscositySequence_le_one n) hz
  choose e hi hd hm he hb using h
  refine ⟨e, fun n ↦ ⟨hi n, hd n, hm n, he n, hb n⟩, ?_⟩
  exact viscousDefect_tendsto_zero period (by omega : 2 ≤ q + 1) S
    (metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N) e hb

end Euler.DriftViscousCorrectionFamily

end

end

section

/-! Drift-aware version: Strong inviscid compactness retaining the quantitative Gevrey metric
energies. -/

noncomputable section

namespace Euler.DriftGevreyInviscidEnergyCompactness

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionLowerData Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants
  Euler.GevreyMetricEstimate Euler.QuadraticSource Euler.PacketWeights Euler.ViscosityDefect
  Euler.DriftViscousCorrectionFamily Euler.CorrectionFamilyCompactness Euler.GevreyFamilyCompactness
  Euler.GevreyEnergyPathLimit
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The Gevrey correction construction produces its strong inviscid limit with both quantitative
energy bounds at every retained cutoff. No convergence, compactness, energy inequality, or
comparison estimate is supplied as a hypothesis. -/
theorem exists_gevrey_inviscid_energy_limit {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (hNfull : q + 1 ≤ N + 6) (R : C(Icc (0 : ℝ) S, ℝ))
    (B : Euler.DriftCorrectionBudget.Budget period (hq.trans (Nat.le_succ q)) D N R)
    (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hρ0 : 0 < ρ0)
    (hdecay : 2 * C * (B.drift + Δ) * S ≤ ρ0 / 2) (hscale : ρ0 * B.full.Rc ≤ 1)
    (hsmall : 2 * B.full.residual * Real.exp (3 * C * S) ≤ Δ / 2)
    (hR : ∀ t, R t = ρ0 - 2 * C * (B.drift + Δ) * t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ u : ℕ → C(Icc (0 : ℝ) S, SobolevSpace period (q + 1)),
      ∃ e : C(Icc (0 : ℝ) S, SobolevSpace period q),
        (∀ n, u n ⟨0, le_rfl, hS.le⟩ = 0 ∧
          (∀ t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
          (∀ t, u n t =
              quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
            ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (u n) t) ∧
          ‖u n‖ ≤ metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N) ∧
        Filter.Tendsto
            (fun n ↦ (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) S) (u n))
          Filter.atTop (𝓝 e) ∧
        e ⟨0, le_rfl, hS.le⟩ = 0 ∧
        (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        ‖e‖ ≤ metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N ∧
        ∀ (P : ℕ) (_ : P ≤ N) (hP : P + 6 ≤ q) t,
          energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤
            2 * B.full.residual * Real.exp (3 * C * t.val) ∧
          energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤ Δ / 2 := by
  have hfamily :=
      Euler.DriftViscousCorrectionFamily.exists_viscous_correction_family period (q := q) hq S hS D
      KG KL KQ hGq hLq hQq hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR hz
  obtain ⟨u, hu, hdefect⟩ := hfamily
  refine ⟨u, ?_⟩
  let M := metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N
  have huM (n : ℕ) : ‖u n‖ ≤ M := (hu n).2.2.2.2
  have hiFamily : ∀ n, u n ⟨0, le_rfl, hS.le⟩ = 0 := fun n ↦ (hu n).1
  have hdFamily : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction :=
    fun n ↦ (hu n).2.1
  have hmFamily : ∀ n t, u n t =
      quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (u n) t :=
    fun n ↦ (hu n).2.2.1
  have heFamily : ∀ n t, energyNorm period N hN (R t) (K.operatorPath period t) (u n t)
      ≤ 2 * B.full.residual * Real.exp (3 * C * t.val) ∧
      energyNorm period N hN (R t) (K.operatorPath period t) (u n t) ≤ Δ / 2 :=
    fun n ↦ (hu n).2.2.2.1
  clear hu hdefect hG hNfull hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR
  have hvc : CauchySeq viscositySequence := viscositySequence_tendsto.cauchySeq
  have hlim :=
      exists_limit_of_gevrey_family period (q := q) hq S hS.le D KG KL KQ hGq hLq hQq N R B.full K
    viscositySequence viscositySequence_pos viscositySequence_le_one hvc
  apply Exists.imp (fun e he ↦ ?_) (hlim u M huM hmFamily hz hdFamily)
  refine ⟨(fun n ↦ ⟨hiFamily n, hdFamily n, hmFamily n, huM n⟩),
    he.1, he.2.1, he.2.2.1, he.2.2.2, ?_⟩
  intro P hPN hP t
  have hconv : Filter.Tendsto (fun n ↦
      (restrictOperator period (Nat.le_succ q)).compLeftContinuous ℝ (Icc (0 : ℝ) S) (u n))
      Filter.atTop (𝓝 e) := by
    simpa only [restrict_eq_truncate] using he.1
  exact ⟨energyNorm_path_limit_bound period (Nat.le_succ q) hN S R B.full.radius_pos
      (K.operatorPath period) u e hconv (fun τ ↦ 2 * B.full.residual * Real.exp (3 * C * τ.val))
      (fun n τ ↦ (heFamily n τ).1) P hPN hP t,
    energyNorm_path_limit_bound period (Nat.le_succ q) hN S R B.full.radius_pos
      (K.operatorPath period) u e hconv (fun _ ↦ Δ / 2)
      (fun n τ ↦ (heFamily n τ).2) P hPN hP t⟩

end Euler.DriftGevreyInviscidEnergyCompactness

end

end
